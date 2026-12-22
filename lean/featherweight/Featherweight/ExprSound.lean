/-
Featherweight Brava — soundness of the expression analysis against `Eval`
(towards T7).

`Sound` shows that each interval operation keeps the concrete result inside
the abstract one. This file lifts that to expressions: what `Proof` computes
for an expression in an abstract state admits what `Eval` computes for it in
any frame the state covers.

* `Conc a v` — the abstract value `a` admits the concrete value `v`. An
  integer (or a decimal's units) lies in the interval (`Itv.mem`); a float
  is admitted only by an interval with both ends infinite (the analysis has no
  float intervals, obligation 5); a collection's length lies in its length
  interval and each element is admitted by its element abstraction; records
  field by field, union members by tag, `@T` as `NONE` or present. `top` and
  `ofTy t` admit everything (typing is a separate invariant, not this one).
* `Covers st env` — every live binding of the frame is admitted by what the
  abstract state knows of its name.

Results:

* `eval_env` — evaluating an expression never changes a binding, whatever
  it calls (`callFn` restores the frame; gateways and `conform` leave it).
* `peval_sound` — the pure evaluation used for path conditions is sound for
  every expression. Its `count` of an untracked collection is bounded by
  `MAX_LENGTH` (R-00-VERIFY-5), so it relies on `RunFits` (R-07-COLL-6 over a
  run), which `Eval` now enforces at every insertion site.
* `aprim_arith_sound`, `quot_sound`, `rem_sound`, … — `aprim` on the
  arithmetic primitives (`add`, `sub`, `mul`, `neg`, `quot`, `rem`,
  `midpoint`, `count`, comparison, `not`).
* `quot_no_div0`, `rem_no_div0`, `aexpr_no_div0` — obligation 3: a divisor
  the analysis accepts is never 0, so an accepted arithmetic expression never
  raises `DivisionByZero`.
* `aexpr_sound` — the full analysis `aexpr` is sound on the arithmetic
  fragment (`Arith`: literals, variables, arithmetic primitives).

Not yet covered (the next layers of T7): `and`/`or` and `if`/`while`, which
need the soundness of `refine`; calls, which need a function-level induction
(the callee's `ensure`); the collection primitives (`index`, `update`,
`append`, …) and positions, which also need the typing invariant of R51.
-/
import Featherweight.FloatSound

namespace Core

/-! ## Expressions leave the frame alone -/

/-- `x` leaves the whole machine state as it found it. -/
def StPres (x : M α) : Prop := ∀ s, ((ExceptT.run x).run s).2 = s

namespace StPres
theorem pure' (a : α) : StPres (pure a : M α) := by intro s; rfl
theorem throw' (e : Signal) : StPres (throw e : M α) := by intro s; rfl
theorem get' : StPres (get : M St) := by intro s; rfl
theorem bind' {x : M α} {f : α → M β} (hx : StPres x) (hf : ∀ a, StPres (f a)) :
    StPres (x >>= f) := by
  intro s
  have h := hx s
  simp only [ExceptT.run_bind, StateT.run_bind]
  generalize StateT.run (ExceptT.run x) s = p at h ⊢
  obtain ⟨r, s1⟩ := p
  cases r with
  | ok a => exact (hf a s1).trans h
  | error e => exact h
theorem mapM' {f : α → M β} (hf : ∀ a, StPres (f a)) : ∀ l : List α, StPres (l.mapM f)
  | [] => pure' _
  | a :: l => by
      simp only [List.mapM_cons]
      exact bind' (hf a) fun b => bind' (mapM' hf l) fun _ => pure' _
theorem map' {f : α → β} {x : M α} (hx : StPres x) : StPres (f <$> x) := by
  rw [← bind_pure_comp]; exact bind' hx fun _ => pure' _
end StPres

macro "stp" : tactic => `(tactic| repeat' (first
  | exact StPres.pure' _
  | exact StPres.throw' _
  | exact StPres.get'
  | refine StPres.bind' ?_ (fun _ => ?_)
  | apply StPres.map'
  | apply StPres.mapM'
  | (unfold stuck)
  | (unfold raise)
  | split))

theorem conform_st (t : Ty) (v : Val) : StPres (conform t v) := (conform_sl t v).state
theorem conformFields_st (fts : List (String × Ty)) (fvs : List (String × Val)) :
    StPres (conformFields fts fvs) := (conformFields_sl fts fvs).state
theorem conformMember_st (tag : String) (p : Val) (ms : List (String × Ty)) :
    StPres (conformMember tag p ms) := (conformMember_sl tag p ms).state

/-- `x` leaves the frame's bindings as it found them. -/
def EnvPres (x : M α) : Prop := ∀ s, ((ExceptT.run x).run s).2.env = s.env

namespace EnvPres
theorem pure' (a : α) : EnvPres (pure a : M α) := by intro s; rfl
theorem throw' (e : Signal) : EnvPres (throw e : M α) := by intro s; rfl
theorem bind' {x : M α} {f : α → M β} (hx : EnvPres x) (hf : ∀ a, EnvPres (f a)) :
    EnvPres (x >>= f) := by
  intro s
  have h := hx s
  simp only [ExceptT.run_bind, StateT.run_bind]
  generalize StateT.run (ExceptT.run x) s = p at h ⊢
  obtain ⟨r, s1⟩ := p
  cases r with
  | ok a => exact (hf a s1).trans h
  | error e => exact h
theorem map' {f : α → β} {x : M α} (hx : EnvPres x) : EnvPres (f <$> x) := by
  rw [← bind_pure_comp]; exact bind' hx fun _ => pure' _
theorem ofSt {x : M α} (h : StPres x) : EnvPres x := fun s => by rw [h s]
theorem getBind {f : St → M β} (hf : ∀ s, ((ExceptT.run (f s)).run s).2.env = s.env) :
    EnvPres (get >>= f) := fun s => hf s
theorem liftExcept' (r : Except Signal α) : EnvPres (liftExcept r) := by
  intro s; cases r <;> rfl
theorem forIn' {f : α → β → M (ForInStep β)} (hf : ∀ a b, EnvPres (f a b)) :
    ∀ (l : List α) (b : β), EnvPres (forIn l b f)
  | [], b => pure' _
  | a :: l, b => by
      simp only [List.forIn_cons]
      refine bind' (hf a b) fun r => ?_
      cases r with
      | done c => exact pure' _
      | yield c => exact forIn' hf l c
end EnvPres

theorem lookup_st (x : String) : StPres (lookup x) := by
  unfold lookup; stp

theorem readVar_st (x : String) : StPres (readVar x) := by
  unfold readVar
  refine StPres.bind' (lookup_st x) fun b => ?_
  stp

theorem liveOwnedUnits_st (prog : Program) : ∀ qs, StPres (liveOwnedUnits prog qs)
  | [] => StPres.pure' _
  | _ :: qs => by
      rw [liveOwnedUnits]
      exact StPres.bind' (lookup_st _) fun _ => StPres.bind' (liveOwnedUnits_st prog qs) fun _ => StPres.pure' _

theorem lentUnits_st (prog : Program) (ps : List (Param × Val)) : StPres (lentUnits prog ps) := by
  unfold lentUnits; stp

theorem findFn_st (cx : Ctx) (f : String) : StPres (findFn cx f) := by
  intro s; unfold findFn; split <;> rfl

theorem checkFx_st (cx : Ctx) (f : String) (i : Bool) (c : FnPanics) : StPres (checkFx cx f i c) := by
  intro s; unfold checkFx; split <;> rfl

/-- The effect check of a call through a function value passes, or is stuck; the state is untouched. -/
theorem checkFx_run (cx : Ctx) (f : String) (i : Bool) (c : FnPanics) (s : St) :
    ((cx.prog.fxTable.get f).fitsFx i c = true ∧ (ExceptT.run (checkFx cx f i c)).run s = (.ok (), s)) ∨
      ∃ m, (ExceptT.run (checkFx cx f i c)).run s = (.error (.stuck m), s) := by
  unfold checkFx
  split
  · exact .inl ⟨‹_›, rfl⟩
  · exact .inr ⟨_, rfl⟩

theorem evalPrim_st (op : Prim) (vs : List Val) : StPres (evalPrim op vs) := by
  intro s
  unfold evalPrim
  split <;> (try unfold orderResult) <;> (try unfold grown) <;> (repeat' split) <;> rfl

theorem checkLive_st (v : Val) : StPres (checkLive v) := by
  unfold checkLive; stp

theorem gatewayStep_env (cx : Ctx) (g : String) (vs : List Val) :
    EnvPres (gatewayStep cx g vs) := by
  unfold gatewayStep
  try dsimp only
  split
  case h_2 => exact EnvPres.throw' _
  case h_1 gw _ =>
    have jp : EnvPres (do
        forIn vs PUnit.unit fun v _ => do
          checkLive v
          pure (ForInStep.yield PUnit.unit)
        let s ← get
        set { s with gwCalls := s.gwCalls + 1, gwLog := (g, vs, s.gwCalls) :: s.gwLog }
        match cx.oracle g vs s.gwCalls with
          | GwResult.foreignFault => throw Signal.fatal
          | GwResult.newHandle => newHandle
          | GwResult.value v => conform (gw : Gateway).result v
          | GwResult.raise _ => stuck s!"gateway {g} answered a panic (§7)" : M Val) := by
      refine EnvPres.bind' (EnvPres.forIn' (fun a _ => ?_) _ _) fun _ => ?_
      · exact EnvPres.bind' (EnvPres.ofSt (checkLive_st a)) fun _ => EnvPres.pure' _
      refine EnvPres.getBind fun s => ?_
      simp only [ExceptT.run_bind, StateT.run_bind]
      split
      · rfl
      · rfl
      · exact EnvPres.ofSt (conform_st _ _) _
      · rfl
    split
    · exact EnvPres.bind' (EnvPres.throw' _) fun _ => jp
    · exact jp

theorem releaseId_env (cx : Ctx) (h : HandleId) : EnvPres (releaseId cx h) := by
  intro s
  rw [releaseId_run]
  split
  · split <;> rfl
  · rfl

theorem releaseUnwind_envG {step : α → M (Option Panic)} (hst : ∀ u, EnvPres (step u)) :
    ∀ (p : Panic) (hs : List α), EnvPres (releaseUnwind step p hs)
  | _, [] => by rw [releaseUnwind]; exact EnvPres.pure' _
  | _, _ :: _ => by
      rw [releaseUnwind]
      exact EnvPres.bind' (hst _) fun q => by
        cases q
        · exact releaseUnwind_envG hst _ _
        · exact releaseUnwind_envG hst _ _

theorem releaseAll_envG {step : α → M (Option Panic)} (hst : ∀ u, EnvPres (step u)) :
    ∀ hs : List α, EnvPres (releaseAll step hs)
  | [] => by rw [releaseAll]; exact EnvPres.pure' _
  | _ :: _ => by
      rw [releaseAll]
      exact EnvPres.bind' (hst _) fun q => by
        cases q
        · exact releaseAll_envG hst _
        · exact EnvPres.map' (releaseUnwind_envG hst _ _)

theorem withExit_envG {step : α → M (Option Panic)} (hst : ∀ u, EnvPres (step u))
    (units : Val → List α) (h : String) (r : Except Signal Unit) :
    EnvPres (withExit step units h r) := by
  unfold withExit withUnwind withNormal
  repeat' (first
    | exact EnvPres.liftExcept' _
    | exact EnvPres.throw' _
    | exact EnvPres.ofSt (lookup_st _)
    | exact releaseAll_envG hst _
    | exact releaseUnwind_envG hst _ _
    | refine EnvPres.bind' ?_ (fun _ => ?_)
    | split)

theorem releaseUnwind_env (cx : Ctx) (p : Panic) (hs : List HandleId) :
    EnvPres (releaseUnwind (releaseId cx) p hs) :=
  releaseUnwind_envG (releaseId_env cx) p hs

theorem releaseAll_env (cx : Ctx) (hs : List HandleId) : EnvPres (releaseAll (releaseId cx) hs) :=
  releaseAll_envG (releaseId_env cx) hs

theorem withExit_env (cx : Ctx) (h : String) (r : Except Signal Unit) :
    EnvPres (withExit (releaseId cx) Val.handles h r) :=
  withExit_envG (releaseId_env cx) Val.handles h r

theorem relStepOf_env {cx : Ctx} {c : Fn → List Val → M (Option Panic)} (hc : ∀ fn vs, EnvPres (c fn vs)) :
    ∀ u, EnvPres (relStepOf cx c u)
  | .handle h => releaseId_env cx h
  | .call fn vs => hc fn vs

/-- A release call keeps the caller's frame: the body runs in its own frame (`frameCall`), and
with no headroom the releases of its arguments keep it too. -/
theorem callRelease_env (cx : Ctx) : ∀ n fn vs, EnvPres (callRelease cx n fn vs)
  | 0, _, _ => by rw [callRelease]; exact EnvPres.throw' _
  | n + 1, fn, vs => by
      rw [callRelease]
      split
      all_goals first
        | refine EnvPres.bind' (EnvPres.throw' _) fun _ => ?_
        | skip
      all_goals
        dsimp only
        refine EnvPres.bind' (fun _ => rfl) fun st => ?_
        split
        · exact EnvPres.map' (releaseUnwind_envG (relStepOf_env (callRelease_env cx n)) _ _)
        · intro s
          rw [frameCall_run]
          split <;> rfl

theorem callFn_env (cx : Ctx) (n : Nat) (fn : Fn) (vs : List Val) : EnvPres (callFn cx n fn vs) := by
  cases n with
  | zero => intro s; rfl
  | succ n =>
    rw [callFn]
    split
    · intro s; rfl
    refine EnvPres.bind' ?_ fun _ => ?_
    · unfold stackMut
      split
      · refine EnvPres.bind' (fun _ => rfl) fun st => ?_
        split
        · exact EnvPres.bind' (releaseUnwind_envG (relStepOf_env (callRelease_env cx n)) _ _)
            fun _ => EnvPres.throw' _
        · exact EnvPres.pure' _
      · exact EnvPres.pure' _
    · intro s
      rw [frameCall_run]
      split <;> rfl

theorem relStep_env (cx : Ctx) (n : Nat) : ∀ u, EnvPres (relStepOf cx (callRelease cx n) u) :=
  relStepOf_env (callRelease_env cx n)

macro "enp" : tactic => `(tactic| repeat' (first
  | exact EnvPres.pure' _
  | exact EnvPres.throw' _
  | exact EnvPres.ofSt (readVar_st _)
  | exact EnvPres.ofSt (findFn_st _ _)
  | exact EnvPres.ofSt (evalPrim_st _ _)
  | exact callFn_env _ _ _ _
  | exact gatewayStep_env _ _ _
  | refine EnvPres.bind' ?_ (fun _ => ?_)
  | apply EnvPres.map'
  | (unfold stuck)
  | (unfold raise)
  | split))

/-- Expressions compute a value or panic; they never change a binding
(rationale 27 §4). -/
theorem eval_env (cx : Ctx) : ∀ n,
    (∀ e, EnvPres (evalExpr cx n e)) ∧ (∀ es, EnvPres (evalArgs cx n es)) ∧
    (∀ fs, EnvPres (evalFields cx n fs))
  | 0 => ⟨fun e => by unfold evalExpr; exact EnvPres.throw' _,
          fun es => by unfold evalArgs; exact EnvPres.throw' _,
          fun fs => by unfold evalFields; exact EnvPres.throw' _⟩
  | n + 1 => by
    obtain ⟨he, ha, hf⟩ := eval_env cx n
    refine ⟨fun e => ?_, fun es => ?_, fun fs => ?_⟩
    · cases e with
      | val v =>
        show EnvPres (if v.fitsB = true then (pure v : M Val) else raise .allocationFailure)
        split
        · exact EnvPres.pure' _
        · exact EnvPres.throw' _
      | var x => exact EnvPres.ofSt (readVar_st _)
      | prim op args =>
        unfold evalExpr
        try dsimp only
        split
        all_goals try (cases ‹Expr.prim op args = _›)
        · exact EnvPres.bind' (he _) fun v => by
            split
            · exact EnvPres.pure' _
            · exact he _
            · exact EnvPres.throw' _
        · exact EnvPres.bind' (he _) fun v => by
            split
            · exact EnvPres.pure' _
            · exact he _
            · exact EnvPres.throw' _
        · exact EnvPres.bind' (ha _) fun _ => EnvPres.ofSt (evalPrim_st _ _)
      | record name fs => exact EnvPres.bind' (hf fs) fun _ => EnvPres.pure' _
      | field r f =>
        refine EnvPres.bind' (he r) fun v => ?_
        try dsimp only
        split
        · split
          · exact EnvPres.pure' _
          · exact EnvPres.throw' _
        · exact EnvPres.throw' _
      | inject t p => exact EnvPres.bind' (he p) fun _ => EnvPres.pure' _
      | call f args =>
        refine EnvPres.bind' (EnvPres.ofSt (findFn_st _ _)) fun fn => ?_
        try dsimp only
        have k : EnvPres (do
            let (r, _) ← callFn cx n fn (← evalArgs cx n args)
            match r with
            | some v => pure v
            | none => stuck s!"{f} returns no value" : M Val) := by
          refine EnvPres.bind' (ha args) fun vs => EnvPres.bind' (callFn_env _ _ _ _) fun rp => ?_
          try dsimp only
          split
          · exact EnvPres.pure' _
          · exact EnvPres.throw' _
        split
        · exact EnvPres.bind' (EnvPres.throw' _) fun _ => k
        · exact k
      | callValue fe args i c =>
        refine EnvPres.bind' (he fe) fun v => ?_
        try dsimp only
        split
        · refine EnvPres.bind' (EnvPres.ofSt (checkFx_st _ _ _ _)) fun _ => ?_
          refine EnvPres.bind' (EnvPres.ofSt (findFn_st _ _)) fun fn => ?_
          refine EnvPres.bind' (ha args) fun vs => EnvPres.bind' (callFn_env _ _ _ _) fun rp => ?_
          try dsimp only
          split
          · exact EnvPres.pure' _
          · exact EnvPres.throw' _
        · exact EnvPres.throw' _
      | gateway g args => exact EnvPres.bind' (ha args) fun _ => gatewayStep_env _ _ _
      | «opaque» ty args w t o c sc i cv => rw [evalExpr_opaque]; exact EnvPres.throw' _
    · cases es with
      | nil => exact EnvPres.pure' _
      | cons a as => exact EnvPres.bind' (he a) fun _ => EnvPres.bind' (ha as) fun _ => EnvPres.pure' _
    · cases fs with
      | nil => exact EnvPres.pure' _
      | cons p fs => exact EnvPres.bind' (he p.2) fun _ => EnvPres.bind' (hf fs) fun _ => EnvPres.pure' _

/-! ## What an abstract value admits -/

open Core.Proof

mutual
/-- `v` is a value bound to `t`: what `conform t` accepts and returns
unchanged (ranges and decimal places checked, floats normalised, every field,
member and element of its declared type). A position is an integer in
`1..MAX_LENGTH`: it was a position of some list when bound (R51). -/
inductive HasTy : Ty → Val → Prop
  | range {nm : String} {lo hi n : Int} {sup : List String} {ex : List (Int × Int)} :
      lo ≤ n → n ≤ hi → inExcept ex n = false → HasTy (.range nm lo hi sup ex) (.int n)
  | integral (n : Int) : HasTy .integral (.int n)
  | decimal {nm : String} {p : Nat} {lo hi u : Int} {sup : List String} :
      lo ≤ u → u ≤ hi → HasTy (.decimal nm p lo hi sup) (.dec u p)
  | float {nm : String} {d : Nat} {lo hi b : UInt64} {sup : List String} : normFloat b = some b →
      fltKey lo ≤ fltKey b → fltKey b ≤ fltKey hi → HasTy (.float nm d lo hi sup) (.flt (Fmt.ofDigits d) b)
  | boolean (b : Bool) : HasTy .boolean (.bool b)
  | enum {nm : String} {lits : List String} {o : Nat} :
      o < lits.length → HasTy (.enum nm lits) (.lit nm o)
  | record {nm : String} {fts : List (String × Ty)} {fvs : List (String × Val)} :
      HasTyFields fts fvs → HasTy (.record nm fts) (.record nm fvs)
  | union {nm : String} {mems : List (String × Ty)} {tag : String} {t : Ty} {p : Val} :
      mems.lookup tag = some t → HasTy t p → HasTy (.union nm mems) (.tagged tag p)
  | none (t : Ty) : HasTy (.opt t) .none
  | some {t : Ty} {v : Val} : HasTy t v → HasTy (.opt t) (.some v)
  | list {t : Ty} {vs : List Val} : (∀ w ∈ vs, HasTy t w) → HasTy (.list t) (.list vs)
  | set {t : Ty} {vs : List Val} : (∀ w ∈ vs, HasTy t w) → HasTy (.set t) (.set vs)
  | map {k v : Ty} {es : List (Val × Val)} :
      (∀ kv ∈ es, HasTy k kv.1) → (∀ kv ∈ es, HasTy v kv.2) → HasTy (.map k v) (.map es)
  | position {xs : String} {n : Int} : 1 ≤ n → n ≤ MAX_LENGTH → HasTy (.position xs) (.int n)
  /-- A closure whose environment holds no handle (bound by `conform`, which checks it). -/
  | fn {ps : List Ty} {r : Ty} {i : Bool} {c : FnPanics} {f : String} {env : Val} :
      env.handles = [] → HasTy (.fn ps r i c) (.closure f env)
  /-- An iterator through values of its element type (bound by `conform`, which checks them). -/
  | iter {t : Ty} {xs : List Val} {pos : Nat} : (∀ w ∈ xs, HasTy t w) → HasTy (.iter t) (.iter (.list xs) pos)
  | handle {nm : String} {h : HandleId} : HasTy (.handle nm) (.handle h)
  /-- A member of a recursive group (#897) whose definition is a record: a record of values of
  the definition's fields, closed with the group (`conform` binds it so). -/
  | namedRecord {n nm : String} {g fts : List (String × Ty)} {fvs : List (String × Val)} :
      g.lookup n = some (.record nm fts) → HasTyFields (Ty.closeFields g fts) fvs →
      HasTy (.named n g) (.record nm fvs)
  /-- A member of a recursive group whose definition is a union: a member's payload, a value of
  the member's type closed with the group. -/
  | namedUnion {n nm tag : String} {g mems : List (String × Ty)} {t : Ty} {p : Val} :
      g.lookup n = some (.union nm mems) → (Ty.closeFields g mems).lookup tag = some t → HasTy t p →
      HasTy (.named n g) (.tagged tag p)

/-- Fields, in order, each a value of its declared type. -/
inductive HasTyFields : List (String × Ty) → List (String × Val) → Prop
  | nil : HasTyFields [] []
  | cons {f : String} {t : Ty} {v : Val} {fts : List (String × Ty)} {fvs : List (String × Val)} :
      HasTy t v → HasTyFields fts fvs → HasTyFields ((f, t) :: fts) ((f, v) :: fvs)
end

mutual
/-- The abstract value admits the concrete one (the concretisation of
`AVal`). `ofTy t` admits exactly the values bound to `t`. -/
inductive Conc : AVal → Val → Prop
  | top (v : Val) : Conc .top v
  | ofTy {t : Ty} {v : Val} : HasTy t v → Conc (.ofTy t) v
  | int {i : Itv} {n : Int} : i.mem n → Conc (.num i) (.int n)
  | dec {i : Itv} {u : Int} (p : Nat) : i.mem u → Conc (.num i) (.dec u p)
  | flt {i : Itv} (f : Fmt) (b : UInt64) : i.lo = none → i.hi = none → Conc (.num i) (.flt f b)
  /-- A float known by its keys (finding #480): not NaN, its key in `l..h`. -/
  | fltv {f : Fmt} {l h : Int} {b : UInt64} : FloatSound.InKeys b l h → Conc (.flt f l h) (.flt f b)
  | bool (b : Bool) : Conc (.bool b) (.bool b)
  /-- An enumeration literal known exactly (finding #971). -/
  | lit (e : String) (o : Nat) : Conc (.lit e o) (.lit e o)
  /-- An enumeration literal known as one of several (finding #1329). -/
  | litIn {e : String} {o : Nat} {os : List Nat} : o ∈ os → Conc (.lits e os) (.lit e o)
  | list {l : Itv} {e : AVal} {vs : List Val} :
      l.mem vs.length → (∀ w ∈ vs, Conc e w) → Conc (.coll l e) (.list vs)
  | set {l : Itv} {e : AVal} {vs : List Val} :
      l.mem vs.length → (∀ w ∈ vs, Conc e w) → Conc (.coll l e) (.set vs)
  /-- An iterator, by what it goes through (R-10-LOOP-4): every element it may yield. -/
  | iter {l : Itv} {e : AVal} {xs : List Val} {pos : Nat} :
      (∀ w ∈ xs, Conc e w) → Conc (.coll l e) (.iter (.list xs) pos)
  /-- A map, with the keys it certainly holds among its keys (finding #878). -/
  | dict {l : Itv} {k e : AVal} {hs : List Val} {es : List (Val × Val)} :
      l.mem es.length → (∀ kv ∈ es, Conc k kv.1) → (∀ kv ∈ es, Conc e kv.2) →
      (∀ x ∈ hs, x ∈ es.map Prod.fst) → Conc (.dict l k e hs) (.map es)
  | record {fs : List (String × AVal)} (n : String) {fvs : List (String × Val)} :
      ConcFields fs fvs → Conc (.record fs) (.record n fvs)
  | tagged {a : AVal} {p : Val} (t : String) : Conc a p → Conc (.tagged t a) (.tagged t p)
  /-- A union value of a listed member (finding #894). -/
  | tags {ms : List (String × AVal)} {t : String} {a : AVal} {p : Val} :
      (t, a) ∈ ms → Conc a p → Conc (.tags ms) (.tagged t p)
  | none (a : AVal) : Conc (.opt a) .none
  | some {a : AVal} {w : Val} : Conc a w → Conc (.opt a) (.some w)
  | present {a : AVal} {w : Val} : Conc a w → Conc (.present a) (.some w)

/-- Fields, in order, with the same names, each admitted. -/
inductive ConcFields : List (String × AVal) → List (String × Val) → Prop
  | nil : ConcFields [] []
  | cons {f : String} {a : AVal} {v : Val} {fs : List (String × AVal)} {fvs : List (String × Val)} :
      Conc a v → ConcFields fs fvs → ConcFields ((f, a) :: fs) ((f, v) :: fvs)
end

/-- A field read: what the abstraction knows of a field admits its value. -/
theorem ConcFields.lookup : ∀ {fs : List (String × AVal)} {fvs : List (String × Val)},
    ConcFields fs fvs → ∀ f w, fvs.lookup f = some w → ∃ a, fs.lookup f = some a ∧ Conc a w
  | _, _, .nil, _, _, h => by simp at h
  | _, _, .cons (f := g) hc rest, f, w, h => by
      simp only [List.lookup_cons] at h ⊢
      split at h
      · cases h; exact ⟨_, rfl, hc⟩
      · exact rest.lookup f w h

/-- A field known anew: replacing what is known of the field a read finds by an abstraction
admitting its value keeps the fields admitted. -/
theorem ConcFields.setField : ∀ {fs : List (String × AVal)} {fvs : List (String × Val)},
    ConcFields fs fvs → ∀ f w a, fvs.lookup f = some w → Conc a w → ConcFields (setFieldAV fs f a) fvs
  | _, _, .nil, _, _, _, h, _ => by simp at h
  | _, _, .cons (f := g) hc rest, f, w, a, h, ha => by
      simp only [List.lookup_cons] at h
      simp only [setFieldAV]
      split at h
      · rename_i hfg
        cases h
        rw [if_pos hfg]
        exact .cons ha rest
      · rename_i hfg
        simp only [hfg, Bool.false_eq_true, ↓reduceIte]
        exact .cons hc (rest.setField f w a h ha)

theorem Char.toNat_le_max (c : Char) : c.toNat ≤ 0x10FFFF := by
  have h := c.valid
  simp only [Char.toNat, UInt32.isValidChar, Nat.isValidChar] at *
  omega

/-- A string's code point is a value of `CodePoint` (`codePointTy`, R-02-CODE-2): a Lean `Char`
is a Unicode scalar value, never a surrogate. -/
theorem hasTy_codePoint (c : Char) : HasTy codePointTy (codePointVal c) := by
  have h := c.valid
  simp only [Char.toNat, UInt32.isValidChar, Nat.isValidChar] at h
  refine .range (Int.natCast_nonneg _) (by have := Char.toNat_le_max c; omega) ?_
  simp only [inExcept, List.any_cons, List.any_nil, Bool.or_false, decide_eq_false_iff_not,
    Char.toNat]
  omega

/-- A code point literal is a value of `CodePoint`. -/
theorem hasTy_cpLit {w : Val} (h : codePointLit w = true) : HasTy codePointTy w := by
  cases w <;> simp [codePointLit] at h
  refine .range (by omega) (by omega) ?_
  simp only [inExcept, List.any_cons, List.any_nil, Bool.or_false, decide_eq_false_iff_not]
  omega

theorem conc_codePoint (c : Char) : Conc (.ofTy codePointTy) (codePointVal c) :=
  .ofTy (hasTy_codePoint c)

/-- A string literal is a `List(CodePoint)` value (R-03-STRING-1, finding #1283). -/
theorem HasTy.string (s : String) : HasTy stringTy (Val.str s) :=
  .list fun w hw => by
    simp only [strElems, List.mem_map] at hw
    obtain ⟨c, _, rfl⟩ := hw
    exact hasTy_codePoint c

/-- A string literal is admitted by an abstraction of a collection whose length and code points it
admits. -/
theorem Conc.str {l : Itv} {e : AVal} {s : String} (hl : l.mem s.length)
    (he : ∀ c ∈ s.toList, Conc e (codePointVal c)) : Conc (.coll l e) (Val.str s) :=
  .list (by simpa [Val.str, strElems, String.length_toList] using hl) fun w hw => by
    simp only [strElems, List.mem_map] at hw
    obtain ⟨c, hc, rfl⟩ := hw
    exact he c hc

theorem mem_keysMeet_left {a b : List Val} {x : Val} (h : x ∈ keysMeet a b) : x ∈ a :=
  (List.mem_filter.mp h).1

theorem mem_keysMeet_right {a b : List Val} {x : Val} (h : x ∈ keysMeet a b) : x ∈ b := by
  have := (List.mem_filter.mp h).2
  simpa using this

theorem mem_ordsJoin_left {x : Nat} : ∀ {ps os : List Nat}, x ∈ os → x ∈ ordsJoin os ps
  | [], _, h => by simpa [ordsJoin] using h
  | p :: ps, os, h => by
      simp only [ordsJoin, List.foldl_cons]
      have := @mem_ordsJoin_left x ps (if os.contains p then os else p :: os)
        (by split <;> simp_all)
      simpa [ordsJoin] using this

theorem mem_ordsJoin_right {x : Nat} : ∀ {ps os : List Nat}, x ∈ ps → x ∈ ordsJoin os ps
  | [], _, h => by cases h
  | p :: ps, os, h => by
      simp only [ordsJoin, List.foldl_cons]
      rcases List.mem_cons.mp h with rfl | hp
      · have := @mem_ordsJoin_left x ps (if os.contains x then os else x :: os)
          (by split <;> simp_all)
        simpa [ordsJoin] using this
      · have := @mem_ordsJoin_right x ps (if os.contains p then os else p :: os) hp
        simpa [ordsJoin] using this

theorem List.lookup_mem' {l : List (String × β)} {x : String} {b : β} (h : l.lookup x = some b) :
    (x, b) ∈ l := by
  induction l with
  | nil => simp at h
  | cons p l ih =>
      obtain ⟨y, c⟩ := p
      simp only [List.lookup_cons] at h
      split at h
      · rename_i hy
        cases h
        have : x = y := by simpa using hy
        subst this
        exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih h)

private theorem opaqueUnionConc {ty : Ty} {v : Val} {ms out : List (String × AVal)}
    (ht : HasTy ty v) (hm : opaqueUnionMembers ty = some ms)
    (incl : ∀ m ∈ ms, m ∈ out) : Conc (.tags out) v := by
  cases ht <;> simp [opaqueUnionMembers, Ty.unfold] at hm
  case namedRecord hl _ => simp [hl, Ty.closeRefs] at hm
  case namedUnion hl hk hp =>
    simp [hl, Ty.closeRefs] at hm
    subst ms
    exact .tags (incl _ (List.mem_map.mpr ⟨_, List.lookup_mem' hk, rfl⟩)) (.ofTy hp)

mutual
/-- Joining keeps every value of the left operand (`if`, `case`, loops). -/
theorem conc_join_left : ∀ {a : AVal} {v : Val} (b : AVal), Conc a v → Conc (a.join b) v
  | _, _, b, .top v => by cases b <;> simp only [AVal.join] <;> exact .top _
  | _, _, b, @Conc.ofTy t _ h => by
      cases b with
      | lit f o => cases t <;> simp only [AVal.join] <;> (try split) <;> first | exact .top _ | exact .ofTy h
      | lits f os => cases t <;> simp only [AVal.join] <;> (try split) <;> first | exact .top _ | exact .ofTy h
      | tagged t p =>
          simp only [AVal.join]
          split
          · exact opaqueUnionConc h (by assumption) (fun _ hx => List.mem_append_left _ hx)
          · exact .top _
      | tags ns =>
          simp only [AVal.join]
          split
          · exact opaqueUnionConc h (by assumption) (fun _ hx => List.mem_append_left _ hx)
          · exact .top _
      | num i => cases t <;> simp only [AVal.join] <;> first | exact .top _ | (cases h; exact .int (Itv.mem_top _))
      | _ => simp only [AVal.join] <;> (try split) <;> first | exact .top _ | exact .ofTy h
  | _, _, b, .int hm => by
      cases b with
      | ofTy t => cases t <;> simp only [AVal.join] <;> first | exact .top _ | exact .int (Itv.mem_top _)
      | _ => simp only [AVal.join] <;> first | exact .top _ | exact .int hm | exact .int (Itv.join_mem_left hm)
  | _, _, b, .dec p hm => by
      cases b with
      | ofTy t => cases t <;> simp only [AVal.join] <;> first | exact .top _ | exact .dec p (Itv.mem_top _)
      | _ => simp only [AVal.join] <;> first | exact .top _ | exact .dec p hm | exact .dec p (Itv.join_mem_left hm)
  | _, _, b, .flt f x h1 h2 => by
      cases b with
      | ofTy t => cases t <;> simp only [AVal.join] <;> first | exact .top _ | exact .flt f x rfl rfl
      | _ => simp only [AVal.join] <;>
        (first | exact .top _ | exact .flt f x h1 h2 | exact .flt f x (Itv.join_lo_none h1) (Itv.join_hi_none h2))
  | _, _, b, .bool v => by
      cases b <;> simp only [AVal.join] <;> (try split) <;> first | exact .top _ | exact .bool v
  | _, _, b, .lit e o => by
      cases b with
      | ofTy t =>
          cases t <;> simp only [AVal.join] <;> (try split) <;>
            first | exact .top _ | (rename_i hc
                                    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
                                    obtain ⟨rfl, hlt⟩ := hc
                                    exact .ofTy (.enum hlt))
      | _ => simp only [AVal.join] <;> (try split) <;> (try split) <;>
            first | exact .top _ | exact .lit e o | exact .litIn (mem_ordsJoin_left (by simp))
  | _, _, b, @Conc.litIn e o os hm => by
      cases b with
      | ofTy t =>
          cases t <;> simp only [AVal.join] <;> (try split) <;>
            first | exact .top _ | (rename_i hc
                                    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
                                      decide_eq_true_eq] at hc
                                    obtain ⟨rfl, hall⟩ := hc
                                    exact .ofTy (.enum (hall o hm)))
      | _ => simp only [AVal.join] <;> (try split) <;>
            first | exact .top _ | exact .litIn hm | exact .litIn (mem_ordsJoin_left hm)
  | _, _, b, .fltv hk => by
      obtain ⟨hn, h1, h2⟩ := hk
      cases b <;> simp only [AVal.join] <;> (try split) <;>
        first | exact .top _ | exact .fltv ⟨hn, by omega, by omega⟩
  | _, _, b, .list hl he => by
      cases b <;> simp only [AVal.join] <;>
        (first | exact .top _ | exact .list hl he | exact .list (Itv.join_mem_left hl) (fun w hw => conc_join_left _ (he w hw)))
  | _, _, b, .set hl he => by
      cases b <;> simp only [AVal.join] <;>
        (first | exact .top _ | exact .set hl he | exact .set (Itv.join_mem_left hl) (fun w hw => conc_join_left _ (he w hw)))
  | _, _, b, .iter he => by
      cases b <;> simp only [AVal.join] <;>
        (first | exact .top _ | exact .iter he | exact .iter (fun w hw => conc_join_left _ (he w hw)))
  | _, _, b, .dict hl hk he hh => by
      cases b <;> simp only [AVal.join] <;>
        (first | exact .top _ | exact .dict hl hk he hh |
          exact .dict (Itv.join_mem_left hl) (fun w hw => conc_join_left _ (hk w hw)) (fun w hw => conc_join_left _ (he w hw))
            (fun x hx => hh x (mem_keysMeet_left hx)))
  | _, _, b, .record n hc => by
      cases b with
      | record fb =>
          simp only [AVal.join]
          split
          · rename_i fs hj
            exact .record n (conc_joinFields_left hc hj)
          · exact .top _
      | _ => simp only [AVal.join] <;> first | exact .top _ | exact .record n hc
  | _, _, b, .tagged t h => by
      cases b with
      | tagged tb pb =>
          simp only [AVal.join]
          split
          · exact .tagged t (conc_join_left _ h)
          · exact .tags (List.mem_cons_self ..) h
      | tags ns => simp only [AVal.join]; exact .tags (List.mem_cons_self ..) h
      | ofTy ty =>
          simp only [AVal.join]
          split
          · exact .tags (List.mem_cons_self ..) h
          · exact .top _
      | _ => simp only [AVal.join] <;> first | exact .top _ | exact .tagged t h
  | _, _, b, .tags hm hc => by
      cases b <;> simp only [AVal.join] <;>
        (try split) <;>
        first | exact .top _ | exact .tags hm hc | exact .tags (List.mem_append_left _ hm) hc
  | _, _, b, .none a => by
      cases b <;> simp only [AVal.join] <;> first | exact .top _ | exact .none _
  | _, _, b, .some h => by
      cases b <;> simp only [AVal.join] <;>
        (first | exact .top _ | exact .some h | exact .some (conc_join_left _ h))
  | _, _, b, .present h => by
      cases b <;> simp only [AVal.join] <;>
        (first | exact .top _ | exact .present h | exact .present (conc_join_left _ h) |
          exact .some (conc_join_left _ h))

theorem conc_joinFields_left : ∀ {fa : List (String × AVal)} {fvs : List (String × Val)}
    {fb fs : List (String × AVal)}, ConcFields fa fvs → joinFields fa fb = some fs → ConcFields fs fvs
  | _, _, fb, fs, .nil, hj => by
      cases fb <;> simp [joinFields] at hj
      subst hj; exact .nil
  | _, _, fb, fs, .cons (a := a) hc rest, hj => by
      cases fb with
      | nil => simp [joinFields] at hj
      | cons gb fb =>
          obtain ⟨g, b⟩ := gb
          simp only [joinFields] at hj
          split at hj
          · simp only [Option.map_eq_map, Option.map_eq_some_iff] at hj
            obtain ⟨rest', hr, rfl⟩ := hj
            exact .cons (conc_join_left b hc) (conc_joinFields_left rest hr)
          · simp at hj
end

mutual
/-- Joining keeps every value of the right operand. -/
theorem conc_join_right : ∀ (a : AVal) {b : AVal} {v : Val}, Conc b v → Conc (a.join b) v
  | a, _, _, .top v => by cases a <;> simp only [AVal.join] <;> exact .top _
  | a, _, _, @Conc.ofTy t _ h => by
      cases a with
      | ofTy a' =>
          simp only [AVal.join]
          split
          · rename_i hb
            rw [eq_of_beq hb]
            exact .ofTy h
          · exact .top _
      | lit f o => cases t <;> simp only [AVal.join] <;> (try split) <;> first | exact .top _ | exact .ofTy h
      | lits f os => cases t <;> simp only [AVal.join] <;> (try split) <;> first | exact .top _ | exact .ofTy h
      | tagged t p =>
          simp only [AVal.join]
          split
          · exact opaqueUnionConc h (by assumption) (fun _ hx => List.mem_cons_of_mem _ hx)
          · exact .top _
      | tags ms =>
          simp only [AVal.join]
          split
          · exact opaqueUnionConc h (by assumption) (fun _ hx => List.mem_append_right _ hx)
          · exact .top _
      | num i => cases t <;> simp only [AVal.join] <;> first | exact .top _ | (cases h; exact .int (Itv.mem_top _))
      | _ => simp only [AVal.join] <;> (try split) <;> first | exact .top _ | exact .ofTy h
  | a, _, _, .int hm => by
      cases a with
      | ofTy t => cases t <;> simp only [AVal.join] <;> first | exact .top _ | exact .int (Itv.mem_top _)
      | _ => simp only [AVal.join] <;> (first | exact .top _ | exact .int hm | exact .int (Itv.join_mem_right hm))
  | a, _, _, .dec p hm => by
      cases a with
      | ofTy t => cases t <;> simp only [AVal.join] <;> first | exact .top _ | exact .dec p (Itv.mem_top _)
      | _ => simp only [AVal.join] <;> (first | exact .top _ | exact .dec p hm | exact .dec p (Itv.join_mem_right hm))
  | a, _, _, .flt f x h1 h2 => by
      cases a with
      | ofTy t => cases t <;> simp only [AVal.join] <;> first | exact .top _ | exact .flt f x rfl rfl
      | _ => simp only [AVal.join] <;>
        (first | exact .top _ | exact .flt f x h1 h2 | exact .flt f x (Itv.join_lo_none' h1) (Itv.join_hi_none' h2))
  | a, _, _, .fltv hk => by
      obtain ⟨hn, h1, h2⟩ := hk
      cases a <;> simp only [AVal.join] <;> (try split) <;>
        (first | exact .top _ | exact .fltv ⟨hn, by omega, by omega⟩ | (rename_i he; subst he; exact .fltv ⟨hn, by omega, by omega⟩))
  | a, _, _, .bool v => by
      cases a <;> simp only [AVal.join] <;> (try split) <;> (first | exact .top _ | exact .bool v | skip)
      rename_i hb
      rw [eq_of_beq hb]
      exact .bool v
  | a, _, _, .lit e o => by
      cases a with
      | ofTy t =>
          cases t <;> simp only [AVal.join] <;> (try split) <;>
            first | exact .top _ | (rename_i hc
                                    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
                                    obtain ⟨rfl, hlt⟩ := hc
                                    exact .ofTy (.enum hlt))
      | lit e' a' =>
          simp only [AVal.join]
          split
          · rename_i h1
            obtain rfl := eq_of_beq h1
            split
            · rename_i h2
              obtain rfl := eq_of_beq h2
              exact .lit _ _
            · exact .litIn (mem_ordsJoin_right (by simp))
          · exact .top _
      | lits e' os' =>
          simp only [AVal.join]
          split
          · rename_i h1
            obtain rfl := eq_of_beq h1
            exact .litIn (mem_ordsJoin_right (by simp))
          · exact .top _
      | _ => simp only [AVal.join] <;> first | exact .top _ | exact .lit e o
  | a, _, _, @Conc.litIn e o os hm => by
      cases a with
      | ofTy t =>
          cases t <;> simp only [AVal.join] <;> (try split) <;>
            first | exact .top _ | (rename_i hc
                                    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
                                      decide_eq_true_eq] at hc
                                    obtain ⟨rfl, hall⟩ := hc
                                    exact .ofTy (.enum (hall o hm)))
      | lit e' a' =>
          simp only [AVal.join]
          split
          · rename_i h1
            obtain rfl := eq_of_beq h1
            exact .litIn (mem_ordsJoin_right hm)
          · exact .top _
      | lits e' os' =>
          simp only [AVal.join]
          split
          · rename_i h1
            obtain rfl := eq_of_beq h1
            exact .litIn (mem_ordsJoin_right hm)
          · exact .top _
      | _ => simp only [AVal.join] <;> first | exact .top _ | exact .litIn hm
  | a, _, _, .list hl he => by
      cases a <;> simp only [AVal.join] <;>
        (first | exact .top _ | exact .list hl he | exact .list (Itv.join_mem_right hl) (fun w hw => conc_join_right _ (he w hw)))
  | a, _, _, .set hl he => by
      cases a <;> simp only [AVal.join] <;>
        (first | exact .top _ | exact .set hl he | exact .set (Itv.join_mem_right hl) (fun w hw => conc_join_right _ (he w hw)))
  | a, _, _, .iter he => by
      cases a <;> simp only [AVal.join] <;>
        (first | exact .top _ | exact .iter he | exact .iter (fun w hw => conc_join_right _ (he w hw)))
  | a, _, _, .dict hl hk he hh => by
      cases a <;> simp only [AVal.join] <;>
        (first | exact .top _ | exact .dict hl hk he hh |
          exact .dict (Itv.join_mem_right hl) (fun w hw => conc_join_right _ (hk w hw)) (fun w hw => conc_join_right _ (he w hw))
            (fun x hx => hh x (mem_keysMeet_right hx)))
  | a, _, _, .record n hc => by
      cases a with
      | record fa =>
          simp only [AVal.join]
          split
          · rename_i fs hj
            exact .record n (conc_joinFields_right hc hj)
          · exact .top _
      | _ => simp only [AVal.join] <;> (first | exact .top _ | exact .record n hc)
  | a, _, _, .tagged t h => by
      cases a with
      | tagged ta pa =>
          simp only [AVal.join]
          split
          · rename_i hb
            have : ta = t := by simpa using hb
            subst this
            exact .tagged ta (conc_join_right _ h)
          · exact .tags (List.mem_cons_of_mem _ (List.mem_cons_self ..)) h
      | tags ms => simp only [AVal.join]; exact .tags (List.mem_append_right _ (List.mem_cons_self ..)) h
      | ofTy ty =>
          simp only [AVal.join]
          split
          · exact .tags (List.mem_append_right _ (List.mem_cons_self ..)) h
          · exact .top _
      | _ => simp only [AVal.join] <;> (first | exact .top _ | exact .tagged t h)
  | a, _, _, .tags hm hc => by
      cases a <;> simp only [AVal.join] <;>
        (try split) <;>
        first | exact .top _ | exact .tags hm hc | exact .tags (List.mem_append_right _ hm) hc |
          exact .tags (List.mem_cons_of_mem _ hm) hc
  | a, _, _, .none b => by
      cases a <;> simp only [AVal.join] <;> (first | exact .top _ | exact .none _)
  | a, _, _, .some h => by
      cases a <;> simp only [AVal.join] <;>
        (first | exact .top _ | exact .some h | exact .some (conc_join_right _ h))
  | a, _, _, .present h => by
      cases a <;> simp only [AVal.join] <;>
        (first | exact .top _ | exact .present h | exact .present (conc_join_right _ h) |
          exact .some (conc_join_right _ h))

theorem conc_joinFields_right : ∀ {fb : List (String × AVal)} {fvs : List (String × Val)}
    {fa fs : List (String × AVal)}, ConcFields fb fvs → joinFields fa fb = some fs → ConcFields fs fvs
  | _, _, fa, fs, .nil, hj => by
      cases fa <;> simp [joinFields] at hj
      subst hj; exact .nil
  | _, _, fa, fs, .cons (f := g) hc rest, hj => by
      cases fa with
      | nil => simp [joinFields] at hj
      | cons fa' fa =>
          obtain ⟨f, a⟩ := fa'
          simp only [joinFields] at hj
          split at hj
          · rename_i hfg
            have : f = g := by simpa using hfg
            subst this
            simp only [Option.map_eq_map, Option.map_eq_some_iff] at hj
            obtain ⟨rest', hr, rfl⟩ := hj
            exact .cons (conc_join_right a hc) (conc_joinFields_right rest hr)
          · simp at hj
end

/-- What a union abstraction knows of a member's payload admits the payload of a value of that
member it admits (finding #894). -/
theorem tagsAt_conc {tag : String} {p : Val} : ∀ {ms : List (String × AVal)} {a : AVal},
    (tag, a) ∈ ms → Conc a p → Conc (tagsAt tag ms) p
  | [], _, hm, _ => by cases hm
  | (t, b) :: ms, a, hm, hc => by
      simp only [tagsAt]
      rcases List.mem_cons.mp hm with he | hm'
      · cases he
        simp only [beq_self_eq_true, ↓reduceIte]
        exact conc_join_left _ hc
      · split
        · exact conc_join_right _ (tagsAt_conc hm' hc)
        · exact tagsAt_conc hm' hc

mutual
/-- A literal's abstraction admits the literal. -/
theorem conc_avalOf : ∀ v : Val, Conc (avalOf v) v
  | .int n => .int (Itv.mem_pt n)
  | .dec u p => .dec p (Itv.mem_pt u)
  | .flt f b => by
      simp only [avalOf]
      split
      · exact .top _
      · rename_i h
        exact .fltv ⟨by simpa using h, Int.le_refl _, Int.le_refl _⟩
  | .bool b => .bool b
  | .lit e o => .lit e o
  | .record n fvs => .record n (conc_avalFields fvs)
  | .tagged t p => .tagged t (conc_avalOf p)
  | .none => .none _
  | .some v => .present (conc_avalOf v)
  | .list vs => .list (Itv.mem_pt _) (conc_avalJoin vs)
  | .set vs => .set (Itv.mem_pt _) (conc_avalJoin vs)
  | .map es => .dict (Itv.mem_pt _) (conc_avalJoinFst es) (conc_avalJoinSnd es) (fun _ h => h)
  | .closure _ _ => .top _
  | .iter _ _ => .top _
  | .handle _ => .top _

theorem conc_avalFields : ∀ fvs : List (String × Val), ConcFields (avalFields fvs) fvs
  | [] => .nil
  | (_, v) :: fs => .cons (conc_avalOf v) (conc_avalFields fs)

theorem conc_avalJoin : ∀ vs : List Val, ∀ w ∈ vs, Conc (avalJoin vs) w
  | [], _, h => by cases h
  | v :: vs, w, h => by
      cases h with
      | head => exact conc_join_left _ (conc_avalOf v)
      | tail _ h => exact conc_join_right _ (conc_avalJoin vs w h)

theorem conc_avalJoinFst : ∀ es : List (Val × Val), ∀ kv ∈ es, Conc (avalJoinFst es) kv.1
  | [], _, h => by cases h
  | (k, v) :: es, kv, h => by
      cases h with
      | head => exact conc_join_left _ (conc_avalOf k)
      | tail _ h => exact conc_join_right _ (conc_avalJoinFst es kv h)

theorem conc_avalJoinSnd : ∀ es : List (Val × Val), ∀ kv ∈ es, Conc (avalJoinSnd es) kv.2
  | [], _, h => by cases h
  | (k, v) :: es, kv, h => by
      cases h with
      | head => exact conc_join_left _ (conc_avalOf v)
      | tail _ h => exact conc_join_right _ (conc_avalJoinSnd es kv h)
end

@[simp] theorem run_pure (a : α) (s : St) : (ExceptT.run (pure a : M α)).run s = (.ok a, s) := rfl
@[simp] theorem run_throw (e : Signal) (s : St) :
    (ExceptT.run (throw e : M α)).run s = (.error e, s) := rfl

theorem conc_int_itv {a : AVal} {n : Int} (h : Conc a (.int n)) : a.itv.mem n := by
  cases h with
  | top => exact Itv.mem_top n
  | ofTy ht =>
      cases ht with
      | range h1 h2 _ => exact Itv.mem_range h1 h2
      | _ => exact Itv.mem_top n
  | int hm => exact hm
theorem conc_dec_itv {a : AVal} {u : Int} {p : Nat} (h : Conc a (.dec u p)) : a.itv.mem u := by
  cases h with
  | top => exact Itv.mem_top u
  | ofTy ht => cases ht <;> exact Itv.mem_top u
  | dec _ hm => exact hm
theorem conc_flt_itv {a : AVal} {f : Fmt} {b : UInt64} (h : Conc a (.flt f b)) : a.itv.lo = none ∧ a.itv.hi = none := by
  cases h with
  | top => exact ⟨rfl, rfl⟩
  | ofTy ht => cases ht <;> exact ⟨rfl, rfl⟩
  | flt _ _ h1 h2 => exact ⟨h1, h2⟩
  | fltv _ => exact ⟨rfl, rfl⟩

/-- Run `evalPrim` on concrete shapes: keep the cases that yield a value. -/
macro "prim_cases" h:ident : tactic => `(tactic| (
  (all_goals (try simp only [evalPrim, stuck, raise, grown, run_pure, run_throw] at $h:ident));
  (all_goals (try split at $h:ident));
  (all_goals (try simp only [run_pure, run_throw, stuck, raise] at $h:ident));
  (all_goals (try cases $h:ident))))

theorem add_sound {a b : AVal} {va vb v : Val} {s s' : St} (ha : Conc a va) (hb : Conc b vb)
    (h : (ExceptT.run (evalPrim .add [va, vb])).run s = (.ok v, s')) :
    Conc (.num (a.itv.add b.itv)) v := by
  cases va <;> cases vb <;> prim_cases h
  · exact .int (Itv.add_mem (conc_int_itv ha) (conc_int_itv hb))
  · exact .dec _ (Itv.add_mem (conc_dec_itv ha) (conc_dec_itv hb))
  · have := conc_flt_itv ha
    exact .flt _ _ (Itv.add_lo_none this.1) (Itv.add_hi_none this.2)

theorem sub_sound {a b : AVal} {va vb v : Val} {s s' : St} (ha : Conc a va) (hb : Conc b vb)
    (h : (ExceptT.run (evalPrim .sub [va, vb])).run s = (.ok v, s')) :
    Conc (.num (a.itv.sub b.itv)) v := by
  cases va <;> cases vb <;> prim_cases h
  · exact .int (Itv.sub_mem (conc_int_itv ha) (conc_int_itv hb))
  · exact .dec _ (Itv.sub_mem (conc_dec_itv ha) (conc_dec_itv hb))
  · have := conc_flt_itv ha
    exact .flt _ _ (Itv.add_lo_none this.1) (Itv.add_hi_none this.2)

theorem mul_sound {a b : AVal} {va vb v : Val} {s s' : St} (ha : Conc a va) (hb : Conc b vb)
    (h : (ExceptT.run (evalPrim .mul [va, vb])).run s = (.ok v, s')) :
    Conc (.num (a.itv.mul b.itv)) v := by
  cases va <;> cases vb <;> prim_cases h
  · exact .int (Itv.mul_mem (conc_int_itv ha) (conc_int_itv hb))
  · exact .dec _ (Itv.mul_mem (conc_dec_itv ha) (conc_dec_itv hb))
  · have := Itv.mul_none (j := b.itv) (conc_flt_itv ha).1
    exact .flt _ _ this.1 this.2

theorem neg_sound {a : AVal} {va v : Val} {s s' : St} (ha : Conc a va)
    (h : (ExceptT.run (evalPrim .neg [va])).run s = (.ok v, s')) :
    Conc (.num a.itv.neg) v := by
  cases va <;> prim_cases h
  · exact .int (Itv.neg_mem (conc_int_itv ha))
  · exact .dec _ (Itv.neg_mem (conc_dec_itv ha))
  · have := conc_flt_itv ha
    exact .flt _ _ (Itv.neg_lo_none this.2) (Itv.neg_hi_none this.1)

theorem midpoint_sound {a b : AVal} {va vb v : Val} {s s' : St} (ha : Conc a va) (hb : Conc b vb)
    (h : (ExceptT.run (evalPrim .midpoint [va, vb])).run s = (.ok v, s')) :
    Conc (.num (a.itv.join b.itv)) v := by
  cases va <;> cases vb <;> prim_cases h
  exact .int (Itv.midpoint_mem (conc_int_itv ha) (conc_int_itv hb))

/-- A float whose key is not 0 is neither `+0.0` nor `-0.0`. -/
theorem fltKey_zero {b : UInt64} (h : (b &&& 0x7FFFFFFFFFFFFFFF == 0) = true) : fltKey b = 0 := by
  have h' : b &&& 0x7FFFFFFFFFFFFFFF = 0 := by simpa using h
  simp [fltKey, h']

/-- What an interval admits of an arithmetic result, `top` admits. -/
theorem conc_num_top {i : Itv} {v : Val} (h : Conc (.num i) v) : Conc (.num .top) v := by
  cases h with
  | int _ => exact .int (Itv.mem_top _)
  | dec p _ => exact .dec p (Itv.mem_top _)
  | flt f b _ _ => exact .flt f b rfl rfl

theorem fmag_ne_zero {y : UInt64} (h : fmag y ≠ 0) : (y &&& 0x7FFFFFFFFFFFFFFF == 0) = false := by
  simp only [beq_eq_false_iff_ne, ne_eq]
  intro e; apply h; simp [fmag, e]

/-- **Float arithmetic is sound** (finding #480): the interval `fltArith` computes
admits the result `evalPrim` computes. -/
theorem fltArith_conc {op : Prim} {a b r : AVal} {va vb v : Val} {s s' : St}
    (hop : op = .add ∨ op = .sub ∨ op = .mul ∨ op = .quot)
    (hr : fltArith op a b = some r) (ha : Conc a va) (hb : Conc b vb)
    (h : (ExceptT.run (evalPrim op [va, vb])).run s = (.ok v, s')) : Conc r v := by
  cases ha <;> (try (simp [fltArith] at hr; done))
  cases hb <;> (try (simp [fltArith] at hr; done))
  rename_i f l1 h1 x hx g l2 h2 y hy
  obtain ⟨rfl, hq, lo, hi, rfl, hk⟩ := FloatSound.fltArith_sound hr hx hy
  rcases hop with rfl | rfl | rfl | rfl
  all_goals simp only [evalPrim, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, run_pure] at h
  · cases h; exact .fltv hk
  · cases h; exact .fltv hk
  · cases h; exact .fltv hk
  · rw [fmag_ne_zero (hq rfl)] at h
    simp only [Bool.false_eq_true, ↓reduceIte, run_pure] at h
    cases h; exact .fltv hk

/-- Binary arithmetic in the analysis (`arith`) is sound. -/
theorem arith_sound {op : Prim} {a b : AVal} {i : Itv} {va vb v : Val} {s s' : St}
    (hop : op = .add ∨ op = .sub ∨ op = .mul) (ha : Conc a va) (hb : Conc b vb)
    (hi : Conc (.num i) v)
    (h : (ExceptT.run (evalPrim op [va, vb])).run s = (.ok v, s')) : Conc (arith op a b i) v := by
  unfold arith
  split
  · rename_i r hr
    exact fltArith_conc (by rcases hop with rfl | rfl | rfl <;> simp) hr ha hb h
  · split
    · exact conc_num_top hi
    · exact hi

/-- Negation in the analysis (`negA`) is sound: the keys of `-x` are those of `x`, negated. -/
theorem negA_sound {a : AVal} {va v : Val} {s s' : St} (ha : Conc a va)
    (hi : Conc (.num a.itv.neg) v)
    (h : (ExceptT.run (evalPrim .neg [va])).run s = (.ok v, s')) : Conc (negA a) v := by
  cases ha with
  | fltv hk =>
      rename_i f l hh x
      simp only [evalPrim, run_pure] at h
      cases h
      obtain ⟨hn, h1, h2⟩ := hk
      refine .fltv ⟨by rw [IeeeSound.nan_neg]; exact hn, ?_, ?_⟩ <;> rw [IeeeSound.fltKey_neg] <;> omega
  | _ => exact hi

theorem quot_sound {a b r : AVal} {pos : Bool} {va vb v : Val} {s s' : St}
    (ha : Conc a va) (hb : Conc b vb) (hr : aprim .quot [a, b] pos = .ok r)
    (h : (ExceptT.run (evalPrim .quot [va, vb])).run s = (.ok v, s')) : Conc r v := by
  simp only [aprim] at hr
  split at hr
  · -- a float divisor known by its keys: the quotient by `fltArith`
    split at hr
    · cases hr
      cases hf : fltArith .quot a _ with
      | some r => exact fltArith_conc (by simp) hf ha hb h
      | none =>
          simp only [Option.getD]
          cases va <;> cases vb <;> prim_cases h
          all_goals (try (split at h <;> (try simp only [run_pure, run_throw, stuck, raise] at h) <;> (try cases h)))
          all_goals first | exact .int (Itv.mem_top _) | exact .flt _ _ rfl rfl
    · simp [unproven, throw, throwThe, MonadExceptOf.throw] at hr
  · -- a float divisor of a known type
    split at hr
    · cases hr
      cases hb with
      | ofTy ht =>
          cases ht
          cases va <;> prim_cases h
          all_goals (try (split at h <;> (try simp only [run_pure, run_throw, stuck, raise] at h) <;> (try cases h)))
          all_goals exact .flt _ _ rfl rfl
    · simp [unproven, throw, throwThe, MonadExceptOf.throw] at hr
  split at hr
  · simp [unproven, throw, throwThe, MonadExceptOf.throw] at hr
  · rename_i hn
    simp only [Bool.not_eq_true] at hn
    cases va <;> cases vb <;> prim_cases h
    · rename_i x y _
      have hx := conc_int_itv ha
      have hy := conc_int_itv hb
      have hy0 : y ≠ 0 := Itv.ne_zero_of_not_has hn hy
      split at hr
      · rename_i w X y0 z h1 h2 h3 h4
        cases hr
        exact .int (Itv.quot_corner_mem (Itv.mem_lo hx h1) (Itv.mem_hi hx h2) (Itv.mem_lo hy h3)
          (Itv.mem_hi hy h4) (Itv.one_sign hn hy h3 h4))
      · cases hr
        refine .int ?_
        split
        · rename_i m hm
          exact Itv.quot_mag_mem hm hx hy0
        · exact Itv.mem_top _
    · have := conc_flt_itv hb
      rw [Itv.has_zero_of_none this.1 this.2] at hn
      cases hn

/-- Obligation 3 for `Math.quotient`: an accepted divisor is never 0. -/
theorem quot_no_div0 {a b r : AVal} {pos : Bool} {va vb : Val} {s s' : St}
    (hb : Conc b vb) (hr : aprim .quot [a, b] pos = .ok r) :
    (ExceptT.run (evalPrim .quot [va, vb])).run s ≠
      (.error (.panic (.runtime .divisionByZero)), s') := by
  simp only [aprim] at hr
  split at hr
  · -- a float divisor known by its keys, which exclude zero
    split at hr
    · rename_i hz
      intro h
      cases hb with
      | fltv hk =>
          obtain ⟨_, h1, h2⟩ := hk
          cases va <;> prim_cases h
          all_goals (try (split at h <;> (try simp only [run_pure, run_throw, stuck, raise] at h) <;> (try cases h)))
          rename_i h0
          have := fltKey_zero h0
          omega
    · simp [unproven, throw, throwThe, MonadExceptOf.throw] at hr
  · -- a float divisor, proven non-zero by its bounds
    split at hr
    · rename_i hz
      intro h
      cases hb with
      | ofTy ht =>
          cases ht
          rename_i bb _ hlo hhi
          cases va <;> prim_cases h
          all_goals (try (split at h <;> (try simp only [run_pure, run_throw, stuck, raise] at h) <;> (try cases h)))
          rename_i h0
          have := fltKey_zero h0
          omega
    · simp [unproven, throw, throwThe, MonadExceptOf.throw] at hr
  split at hr
  · simp [unproven, throw, throwThe, MonadExceptOf.throw] at hr
  · rename_i hn
    simp only [Bool.not_eq_true] at hn
    intro h
    cases va <;> cases vb <;> prim_cases h
    · rename_i x y hy
      exact Itv.ne_zero_of_not_has hn (conc_int_itv hb) (by simpa using hy)
    · have := conc_flt_itv hb
      rw [Itv.has_zero_of_none this.1 this.2] at hn
      cases hn

/-- `round(a / b, to = T, mode = m)`: the rounded quotient lies in the scaled
corner interval (R-09-DIV-6). -/
theorem roundDiv_sound {a b r : AVal} {pos : Bool} {pa pb pr : Nat} {md : RoundMode} {va vb v : Val}
    {s s' : St} (ha : Conc a va) (hb : Conc b vb) (hr : aprim (.roundDiv pa pb pr md) [a, b] pos = .ok r)
    (h : (ExceptT.run (evalPrim (.roundDiv pa pb pr md) [va, vb])).run s = (.ok v, s')) : Conc r v := by
  simp only [aprim] at hr
  split at hr
  · simp [unproven, throw, throwThe, MonadExceptOf.throw] at hr
  · rename_i hn
    simp only [Bool.not_eq_true] at hn
    cases va <;> cases vb <;> prim_cases h
    rename_i u p v' q hpq
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hpq
    obtain ⟨rfl, rfl⟩ := hpq
    split at h
    · cases h
    · cases h
      have hx := conc_dec_itv ha
      have hy := conc_dec_itv hb
      split at hr
      · rename_i w X y0 z h1 h2 h3 h4
        cases hr
        have hc1 := Itv.pow10_pos (q + pr)
        have hc2 := Itv.pow10_pos p
        exact .dec _ (Itv.roundDiv_mem md (Itv.scale_le (Itv.mem_lo hx h1) hc1)
          (Itv.scale_le (Itv.mem_hi hx h2) hc1) (Itv.scale_le (Itv.mem_lo hy h3) hc2)
          (Itv.scale_le (Itv.mem_hi hy h4) hc2) (Itv.scale_sign (Itv.one_sign hn hy h3 h4) hc2))
      · cases hr; exact .dec _ (Itv.mem_top _)

/-- Rounding decimal units to an integer uses the same bounds as a rounded quotient
by the positive power of ten fixed by the operand's places. -/
theorem decInt_sound {a r : AVal} {pos : Bool} {places : Nat} {mode : RoundMode} {input result : Val}
    {s s' : St} (c : Conc a input) (hr : aprim (.decInt places mode) [a] pos = .ok r)
    (h : (ExceptT.run (evalPrim (.decInt places mode) [input])).run s = (.ok result, s')) :
    Conc r result := by
  cases input <;> prim_cases h
  rename_i units p hp
  simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hp
  subst p
  have hu := conc_dec_itv c
  simp only [aprim] at hr
  split at hr
  · rename_i lo hi hlo hhi
    cases hr
    exact .int (Itv.roundDiv_mem mode (Itv.mem_lo hu hlo) (Itv.mem_hi hu hhi)
      (Int.le_refl _) (Int.le_refl _) (Or.inl (Itv.pow10_pos places)))
  · cases hr
    exact .int (Itv.mem_top _)

/-- `a ** n` (R-00-REALPOW-1): an integer or decimal power lies in `Itv.powN`; a
float power's key lies between the rounded powers of the key interval's ends. -/
theorem pow_sound {a r : AVal} {pos : Bool} {n : Nat} {va v : Val} {s s' : St}
    (ha : Conc a va) (hr : aprim (.pow n) [a] pos = .ok r)
    (h : (ExceptT.run (evalPrim (.pow n) [va])).run s = (.ok v, s')) : Conc r v := by
  by_cases hf : ∃ f l hh, a = .flt f l hh
  · obtain ⟨f, l, hh, rfl⟩ := hf
    cases ha with
    | fltv hk =>
        simp only [evalPrim, run_pure] at h; cases h
        simp only [aprim, apowF] at hr
        split at hr
        · simp [unproven, throw, throwThe, MonadExceptOf.throw] at hr
        · split at hr
          · rename_i hfin
            cases hr
            have fa := FloatSound.finite_of_inKeys hk hfin
            obtain ⟨hkey, hn⟩ := IeeeSound.fltKey_fltPow f n fa
            have x1 := IeeeSound.keyVal_mono hk.2.1
            have x2 := IeeeSound.keyVal_mono hk.2.2
            have hb := Itv.pow_bounds n x1 x2
            have hU : (0 : Int) ≤ unitScale := by omega
            refine .fltv ⟨hn, ?_, ?_⟩ <;> rw [hkey] <;> apply IeeeSound.rkey_mono <;>
              apply IeeeSound.div_le_div_r _ (IeeeSound.powScale_pos n) <;> apply FloatSound.intCast_le <;>
              exact Int.mul_le_mul_of_nonneg_right (by omega) hU
          · cases hr; exact .flt _ _ rfl rfl
  · simp only [aprim] at hr
    split at hr
    · exact absurd ⟨_, _, _, rfl⟩ hf
    · cases hr
      cases va <;> prim_cases h
      · exact .int (Itv.powN_mem n (conc_int_itv ha))
      · exact .dec _ (Itv.powN_mem n (conc_dec_itv ha))
      · have := conc_flt_itv ha
        exact .flt _ _ (by unfold Itv.powN; rw [this.1]; rfl) (by unfold Itv.powN; rw [this.1]; rfl)

/-- A float power of a base known by its keys: what `apowF` bounds. -/
theorem apowF_sound {f : Fmt} {l hh : Int} {b : UInt64} {n : Nat} {r : AVal} (s : St)
    (ha : Conc (.flt f l hh) (.flt f b)) (hr : apowF n f l hh = .ok r) :
    Conc r (.flt f (fltPow f n b)) :=
  pow_sound (pos := false) (s := s) (s' := s) ha (by simpa only [aprim] using hr)
    (by simp only [evalPrim, run_pure])

/-- The join `apowHull` over the exponents `n..n+w` holds each of their powers. -/
theorem apowHull_sound {f : Fmt} {l hh : Int} {b : UInt64} (s : St)
    (ha : Conc (.flt f l hh) (.flt f b)) :
    ∀ (w n j : Nat) {r : AVal}, apowHull f l hh n w = .ok r → n ≤ j → j ≤ n + w →
      Conc r (.flt f (fltPow f j b))
  | 0, n, j, r, hr, h1, h2 => by
      have : j = n := by omega
      subst this; exact apowF_sound s ha (by simpa only [apowHull] using hr)
  | w + 1, n, j, r, hr, h1, h2 => by
      simp only [apowHull] at hr
      split at hr
      · rename_i r1 q h3 h4
        cases hr
        by_cases hj : j = n
        · subst hj; exact conc_join_left _ (apowF_sound s ha h3)
        · exact conc_join_right _ (apowHull_sound s ha w (n + 1) j h4 (by omega) (by omega))
      · cases hr
      · cases hr

/-- What `aprim .powI` returns: an unbounded number, or the join over a bounded,
non-negative exponent interval of a float base's powers. -/
theorem aprim_powI_cases {a e r : AVal} {pos : Bool} (hr : aprim .powI [a, e] pos = .ok r) :
    r = .num .top ∨ ∃ f l hh m M, a = .flt f l hh ∧ e.itv.lo = some m ∧ e.itv.hi = some M ∧
      0 ≤ m ∧ M ≤ m + 16 ∧ apowHull f l hh m.toNat (M - m).toNat = .ok r := by
  simp only [aprim] at hr
  split at hr
  · rename_i f l hh
    split at hr
    · simp [unproven, throw, throwThe, MonadExceptOf.throw] at hr
    · split at hr
      · rename_i m M hlo hhi
        split at hr
        · rename_i hmM
          exact .inr ⟨f, l, hh, m, M, rfl, hlo, hhi, hmM.1, hmM.2, hr⟩
        · cases hr; exact .inl rfl
      · cases hr; exact .inl rfl
  · cases hr; exact .inl rfl

/-- `x ** k` with a run-time exponent (R-00-REALPOW-1): an exponent known in `m..M`
(`0 ≤ m`, `M ≤ m + 16`) is one of those powers, so the result lies in their join. -/
theorem powI_sound {a e r : AVal} {pos : Bool} {va ve v : Val} {s s' : St}
    (ha : Conc a va) (he : Conc e ve) (hr : aprim .powI [a, e] pos = .ok r)
    (h : (ExceptT.run (evalPrim .powI [va, ve])).run s = (.ok v, s')) : Conc r v := by
  rcases aprim_powI_cases hr with rfl | ⟨f, l, hh, m, M, rfl, hlo, hhi, hm, hM, hr'⟩
  · cases va <;> cases ve <;> prim_cases h <;> exact .flt _ _ rfl rfl
  · cases ha with
    | fltv hk =>
      cases ve <;> prim_cases h
      all_goals
        rename_i k hk0
        have hmem := conc_int_itv he
        have k1 := Itv.mem_lo hmem hlo
        have k2 := Itv.mem_hi hmem hhi
        first
          | omega
          | exact apowHull_sound s (.fltv hk) (M - m).toNat m.toNat k.toNat hr' (by omega) (by omega)

/-! ### Integer powers with a run-time exponent (`Prim.ipow`, finding #996) -/

theorem ipow_mono_nonneg {a b : Int} (k : Nat) (h0 : 0 ≤ a) (h : a ≤ b) : a ^ k ≤ b ^ k := by
  have ha : a = (a.toNat : Int) := (Int.toNat_of_nonneg h0).symm
  have hb : b = (b.toNat : Int) := (Int.toNat_of_nonneg (Int.le_trans h0 h)).symm
  rw [ha, hb, ← Int.natCast_pow, ← Int.natCast_pow]
  exact Int.ofNat_le.mpr (Nat.pow_le_pow_left (by omega) k)

theorem ipow_mono_exp {a : Int} {j k : Nat} (h1 : 1 ≤ a) (h : j ≤ k) : a ^ j ≤ a ^ k := by
  have ha : a = (a.toNat : Int) := (Int.toNat_of_nonneg (by omega)).symm
  rw [ha, ← Int.natCast_pow, ← Int.natCast_pow]
  exact Int.ofNat_le.mpr (Nat.pow_le_pow_right (by omega) h)

theorem ipow_box {lo hi a : Int} {m M k : Nat} (h1 : 1 ≤ lo) (hl : lo ≤ a) (hh : a ≤ hi)
    (hm : m ≤ k) (hM : k ≤ M) : lo ^ m ≤ a ^ k ∧ a ^ k ≤ hi ^ M :=
  ⟨Int.le_trans (ipow_mono_exp h1 hm) (ipow_mono_nonneg k (by omega) hl),
   Int.le_trans (ipow_mono_nonneg k (by omega) hh) (ipow_mono_exp (by omega) hM)⟩

theorem ipow_mem {b : Itv} {x m k : Int} {M : Option Int}
    (hx : b.mem x) (hm0 : 0 ≤ m) (hmk : m ≤ k) (hM : ∀ M', M = some M' → k ≤ M') :
    (b.ipow m M).mem (x ^ k.toNat) := by
  cases hlo : b.lo with
  | none => simp only [Itv.ipow, hlo]; exact Itv.mem_top _
  | some lo =>
  cases hhi : b.hi with
  | none => simp only [Itv.ipow, hlo, hhi]; exact Itv.mem_top _
  | some hi =>
  cases hMe : M with
  | none => simp only [Itv.ipow, hlo, hhi, hMe]; exact Itv.mem_top _
  | some M' =>
  have hl := Itv.mem_lo hx hlo
  have hh := Itv.mem_hi hx hhi
  have hkM := hM M' hMe
  simp only [Itv.ipow, hlo, hhi, hMe]
  split
  · split
    · rename_i h1
      obtain ⟨a1, a2⟩ := ipow_box h1 hl hh (show m.toNat ≤ k.toNat by omega) (show k.toNat ≤ M'.toNat by omega)
      exact Itv.mem_range a1 a2
    · split
      · rename_i _ h0
        refine Itv.mem_range (Int.pow_nonneg (by omega)) ?_
        by_cases hx0 : x = 0
        · subst hx0
          cases hk : k.toNat with
          | zero => simp only [Int.pow_zero]; exact Int.le_max_left _ _
          | succ j =>
              simp only [Int.pow_succ, Int.mul_zero]
              exact Int.le_trans (by decide) (Int.le_max_left _ _)
        · have h1 : 1 ≤ x := by omega
          exact Int.le_trans (ipow_box h1 (Int.le_refl x) hh (Nat.zero_le k.toNat)
            (show k.toNat ≤ M'.toNat by omega)).2 (Int.le_max_right _ _)
      · have hB : x.natAbs ≤ max lo.natAbs hi.natAbs := by omega
        have hmag : (x ^ k.toNat).natAbs ≤ max 1 ((max lo.natAbs hi.natAbs) ^ M'.toNat) := by
          rw [Int.natAbs_pow]
          have hb1 : 1 ≤ max lo.natAbs hi.natAbs := by omega
          exact Nat.le_trans (Nat.le_trans (Nat.pow_le_pow_left hB _)
            (Nat.pow_le_pow_right hb1 (show k.toNat ≤ M'.toNat by omega))) (Nat.le_max_right _ _)
        refine Itv.mem_range ?_ ?_ <;> omega
  · exact Itv.mem_top _

/-- `a ** k` on integers (R-00-SEM_ARITH-1): the power of a base in `a`'s interval and an
exponent in `e`'s, which `aprim` has proven non-negative, lies in `Itv.ipow`. -/
theorem ipow_sound {a e r : AVal} {pos : Bool} {va ve v : Val} {s s' : St}
    (ha : Conc a va) (he : Conc e ve) (hr : aprim .ipow [a, e] pos = .ok r)
    (h : (ExceptT.run (evalPrim .ipow [va, ve])).run s = (.ok v, s')) : Conc r v := by
  simp only [aprim] at hr
  split at hr
  · rename_i m hlo
    split at hr
    · rename_i hm0
      cases hr
      cases va <;> cases ve <;> prim_cases h
      rename_i x k hk
      have hx := conc_int_itv ha
      have hkm := conc_int_itv he
      exact .int (ipow_mem hx hm0 (Itv.mem_lo hkm hlo) (fun M' hM' => Itv.mem_hi hkm hM'))
    · simp [unproven, throw, throwThe, MonadExceptOf.throw] at hr
  · simp [unproven, throw, throwThe, MonadExceptOf.throw] at hr

/-- `a ** k` on integers in a path condition (`peval`, finding #991): an evaluation that
succeeds has `k ≥ 0`, so the power lies in `Itv.ipow` from `max 0 lo`. -/
theorem ipow_peval_sound {a e : AVal} {va ve v : Val} {s s' : St}
    (ha : Conc a va) (he : Conc e ve)
    (h : (ExceptT.run (evalPrim .ipow [va, ve])).run s = (.ok v, s')) :
    Conc (.num (a.itv.ipow (max 0 (e.itv.lo.getD 0)) e.itv.hi)) v := by
  cases va <;> cases ve <;> prim_cases h
  rename_i x k hk
  have hx := conc_int_itv ha
  have hkm := conc_int_itv he
  refine .int (ipow_mem hx (Int.le_max_left _ _) ?_ (fun M' hM' => Itv.mem_hi hkm hM'))
  cases hlo : e.itv.lo with
  | none => simp only [Option.getD_none]; omega
  | some m => have := Itv.mem_lo hkm hlo; simp only [Option.getD_some]; omega

/-- The Euclidean remainder of two integers known exactly in a path condition (`peval`,
finding #996): that remainder. -/
theorem rem_peval_sound {a b : AVal} {va vb v : Val} {s s' : St} (ha : Conc a va) (hb : Conc b vb)
    (h : (ExceptT.run (evalPrim .rem [va, vb])).run s = (.ok v, s')) :
    Conc (match a.itv.lo, a.itv.hi, b.itv.lo, b.itv.hi with
      | some x, some x', some k, some k' =>
          if x = x' ∧ k = k' ∧ k ≠ 0 then AVal.num (.pt (x.emod k)) else .top
      | _, _, _, _ => .top) v := by
  cases va <;> cases vb <;> prim_cases h
  rename_i n m hm
  have hx := conc_int_itv ha
  have hk := conc_int_itv hb
  split
  · rename_i x x' k k' h1 h2 h3 h4
    split
    · rename_i hc
      obtain ⟨rfl, rfl, -⟩ := hc
      have e1 := Itv.mem_lo hx h1
      have e2 := Itv.mem_hi hx h2
      have e3 := Itv.mem_lo hk h3
      have e4 := Itv.mem_hi hk h4
      have hn : n = x := by omega
      have hmk : m = k := by omega
      subst hn; subst hmk
      exact .int (Itv.mem_range (Int.le_refl _) (Int.le_refl _))
    · exact .top _
  · exact .top _

/-- The Euclidean quotient by a positive literal in a path condition (`peval`, finding #996):
between the quotients of the dividend's bounds. -/
theorem quot_peval_sound {a : AVal} {c : Int} {va v : Val} {s s' : St} (ha : Conc a va)
    (h : (ExceptT.run (evalPrim .quot [va, .int c])).run s = (.ok v, s')) :
    Conc (if 0 < c then
        match a.itv.lo, a.itv.hi with
        | some w, some x => AVal.num (.range (w / c) (x / c))
        | _, _ => .top
      else .top) v := by
  split
  · rename_i hc
    obtain ⟨y, rfl, rfl⟩ : ∃ y, va = .int y ∧ v = .int (y / c) := by
      cases va <;> simp [evalPrim] at h <;> (try split at h) <;> (try cases h) <;> (try simp_all) <;> rfl
    have hm := conc_int_itv ha
    split
    · rename_i w x hw hx
      exact .int (Itv.mem_range (Int.ediv_le_ediv hc (Itv.mem_lo hm hw)) (Int.ediv_le_ediv hc (Itv.mem_hi hm hx)))
    · exact .top _
  · exact .top _

/-- An accepted integer power raises no `RangeOverflow`: its exponent is not negative. -/
theorem ipow_no_neg {a e r : AVal} {pos : Bool} {va ve : Val} {s s' : St}
    (he : Conc e ve) (hr : aprim .ipow [a, e] pos = .ok r) :
    (ExceptT.run (evalPrim .ipow [va, ve])).run s ≠
      (.error (.panic (.runtime .rangeOverflow)), s') := by
  intro h
  simp only [aprim] at hr
  split at hr
  · rename_i m hlo
    split at hr
    · rename_i hm0
      cases va <;> cases ve <;> prim_cases h
      rename_i x k hk
      have := Itv.mem_lo (conc_int_itv he) hlo
      omega
    · simp [unproven, throw, throwThe, MonadExceptOf.throw] at hr
  · simp [unproven, throw, throwThe, MonadExceptOf.throw] at hr

/-- An exponent `±0.0` gives exactly `1.0` (IEEE 754 `pow`; `fltPowR`). -/
theorem fltPowR_zero {f : Fmt} {a b : UInt64} (hb : fltKey b = 0) : fltPowR f a b = fltOneBits := by
  have : b &&& 0x7FFFFFFFFFFFFFFF = 0 := by
    have h2 : ((b &&& 0x7FFFFFFFFFFFFFFF).toNat : Int) = 0 := by
      unfold fltKey at hb; simp only at hb; split at hb <;> omega
    apply UInt64.toNat_inj.mp; simp only [UInt64.toNat_zero]; omega
  simp [fltPowR, this]

/-- `x ** y` with an exponent of the base's type (R-00-REALPOW-1): an exponent known to be
`±0.0` gives `1.0`; any other accepted power is unbounded, so admitted. -/
theorem powR_sound {a e r : AVal} {pos : Bool} {va ve v : Val} {s s' : St}
    (ha : Conc a va) (he : Conc e ve) (hr : aprim .powR [a, e] pos = .ok r)
    (h : (ExceptT.run (evalPrim .powR [va, ve])).run s = (.ok v, s')) : Conc r v := by
  simp only [aprim] at hr
  split at hr
  · split at hr
    · split at hr
      · rename_i hz
        cases hr
        cases ha with
        | fltv hk =>
          cases he with
          | fltv hk2 =>
            prim_cases h
            obtain ⟨_, k1, k2⟩ := hk2
            rw [fltPowR_zero (by omega)]
            exact .fltv ⟨by decide, Int.le_refl _, Int.le_refl _⟩
      · cases hr
        cases va <;> cases ve <;> prim_cases h <;> exact .flt _ _ rfl rfl
    · simp [unproven, throw, throwThe, MonadExceptOf.throw] at hr
  · simp [unproven, throw, throwThe, MonadExceptOf.throw] at hr

/-- Obligation 3 for `round(a / b, …)`: an accepted divisor is never 0. -/
theorem roundDiv_no_div0 {a b r : AVal} {pos : Bool} {pa pb pr : Nat} {md : RoundMode} {va vb : Val}
    {s s' : St} (hb : Conc b vb) (hr : aprim (.roundDiv pa pb pr md) [a, b] pos = .ok r) :
    (ExceptT.run (evalPrim (.roundDiv pa pb pr md) [va, vb])).run s ≠
      (.error (.panic (.runtime .divisionByZero)), s') := by
  simp only [aprim] at hr
  split at hr
  · simp [unproven, throw, throwThe, MonadExceptOf.throw] at hr
  · rename_i hn
    simp only [Bool.not_eq_true] at hn
    intro h
    cases va <;> cases vb <;> prim_cases h
    split at h
    · rename_i hv
      exact Itv.ne_zero_of_not_has hn (conc_dec_itv hb) (by simpa using hv)
    · cases h

theorem rem_sound {a b r : AVal} {pos : Bool} {va vb v : Val} {s s' : St}
    (hb : Conc b vb) (hr : aprim .rem [a, b] pos = .ok r)
    (h : (ExceptT.run (evalPrim .rem [va, vb])).run s = (.ok v, s')) : Conc r v := by
  simp only [aprim] at hr
  split at hr
  · simp [unproven, throw, throwThe, MonadExceptOf.throw] at hr
  · rename_i hn
    simp only [Bool.not_eq_true] at hn
    cases va <;> cases vb <;> prim_cases h
    cases hr
    rename_i x y _
    have hm := conc_int_itv hb
    have hy : y ≠ 0 := Itv.ne_zero_of_not_has hn hm
    refine .int ?_
    split
    · rename_i m hmag
      exact Itv.rem_mag_mem hmag hm hy
    · exact Itv.rem_nonneg_mem hy

/-- Obligation 3 for `Math.remainder`. -/
theorem rem_no_div0 {a b r : AVal} {pos : Bool} {va vb : Val} {s s' : St}
    (hb : Conc b vb) (hr : aprim .rem [a, b] pos = .ok r) :
    (ExceptT.run (evalPrim .rem [va, vb])).run s ≠
      (.error (.panic (.runtime .divisionByZero)), s') := by
  simp only [aprim] at hr
  split at hr
  · simp [unproven, throw, throwThe, MonadExceptOf.throw] at hr
  · rename_i hn
    simp only [Bool.not_eq_true] at hn
    intro h
    cases va <;> cases vb <;> prim_cases h
    rename_i x y hy
    exact Itv.ne_zero_of_not_has hn (conc_int_itv hb) (by simpa using hy)

theorem bind_ok {x : M α} {f : α → M β} {s s2 : St} {b : β}
    (h : (ExceptT.run (x >>= f)).run s = (.ok b, s2)) :
    ∃ a s1, (ExceptT.run x).run s = (.ok a, s1) ∧ (ExceptT.run (f a)).run s1 = (.ok b, s2) := by
  simp only [ExceptT.run_bind, StateT.run_bind] at h
  generalize hp : StateT.run (ExceptT.run x) s = p at h
  obtain ⟨r, s1⟩ := p
  cases r with
  | ok a => exact ⟨a, s1, rfl, h⟩
  | error e => cases h

theorem bind_err {x : M α} {f : α → M β} {s s2 : St} {e : Signal}
    (h : (ExceptT.run (x >>= f)).run s = (.error e, s2)) :
    (∃ s1, (ExceptT.run x).run s = (.error e, s1)) ∨
    ∃ a s1, (ExceptT.run x).run s = (.ok a, s1) ∧ (ExceptT.run (f a)).run s1 = (.error e, s2) := by
  simp only [ExceptT.run_bind, StateT.run_bind] at h
  generalize hp : StateT.run (ExceptT.run x) s = p at h
  obtain ⟨r, s1⟩ := p
  cases r with
  | ok a => exact .inr ⟨a, s1, rfl, h⟩
  | error e' => cases h; exact .inl ⟨s1, rfl⟩

theorem evalExpr_prim {cx : Ctx} {n : Nat} {op : Prim} {args : List Expr}
    (h1 : op ≠ .and) (h2 : op ≠ .or) :
    evalExpr cx (n + 1) (.prim op args) = (do evalPrim op (← evalArgs cx n args)) := by
  cases op <;> first | (exact absurd rfl h1) | (exact absurd rfl h2) | (rw [evalExpr] <;> (intro _ _ h; cases h))

theorem aexpr_prim {fc : PCx} {st : AState} {op : Prim} {args : List Expr}
    (h1 : op ≠ .and) (h2 : op ≠ .or) :
    aexpr fc st (.prim op args) =
      (do
        let r ← aprimK op (← aargs fc st args) (positionedSubscript fc.prog fc.fn st op args || relSubscript fc st op args || relSlice fc st op args)
          (litKey args) (litPrefix op args)
        fceil fc st op args r
        pure (relMeetC fc fc.fs st (.prim op args) r)) := by
  cases op <;> first | (exact absurd rfl h1) | (exact absurd rfl h2) | (rw [aexpr] <;> (intro _ _ h; cases h))

/-- An accepted primitive application: its arguments and the primitive are
accepted (the float ceiling, `fceil`, is acceptance only), and the result is the
primitive's met with the facts in scope (`relMeetC`, finding #701). -/
theorem aexpr_prim_ok_of {fc : PCx} {st : AState} {op : Prim} {args : List Expr} {r : AVal}
    (hr : (do
        let r ← aprimK op (← aargs fc st args) (positionedSubscript fc.prog fc.fn st op args || relSubscript fc st op args || relSlice fc st op args)
          (litKey args) (litPrefix op args)
        fceil fc st op args r
        pure (relMeetC fc fc.fs st (.prim op args) r) : P AVal) = .ok r) :
    ∃ avs r0, aargs fc st args = .ok avs ∧
      aprimK op avs (positionedSubscript fc.prog fc.fn st op args || relSubscript fc st op args || relSlice fc st op args) (litKey args) (litPrefix op args) = .ok r0 ∧
      r = relMeetC fc fc.fs st (.prim op args) r0 := by
  cases ha : aargs fc st args with
  | error e => rw [ha] at hr; cases hr
  | ok avs =>
      rw [ha] at hr
      cases hp : aprimK op avs (positionedSubscript fc.prog fc.fn st op args || relSubscript fc st op args || relSlice fc st op args) (litKey args) (litPrefix op args) with
      | error e => simp [hp, bind, Except.bind] at hr
      | ok r' =>
          cases hc : fceil fc st op args r' with
          | error e => simp [hp, hc, bind, Except.bind] at hr
          | ok u =>
              simp [hp, hc, bind, Except.bind, pure, Except.pure] at hr
              exact ⟨avs, r', rfl, hp, hr.symm⟩

theorem aexpr_prim_ok {fc : PCx} {st : AState} {op : Prim} {args : List Expr} {r : AVal}
    (h1 : op ≠ .and) (h2 : op ≠ .or) (hr : aexpr fc st (.prim op args) = .ok r) :
    ∃ avs r0, aargs fc st args = .ok avs ∧
      aprimK op avs (positionedSubscript fc.prog fc.fn st op args || relSubscript fc st op args || relSlice fc st op args) (litKey args) (litPrefix op args) = .ok r0 ∧
      r = relMeetC fc fc.fs st (.prim op args) r0 := by
  rw [aexpr_prim h1 h2] at hr
  exact aexpr_prim_ok_of hr

/-- Two lists related element by element. -/
inductive All2 (R : α → β → Prop) : List α → List β → Prop
  | nil : All2 R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} : R a b → All2 R as bs → All2 R (a :: as) (b :: bs)

theorem All2.imp {R S : α → β → Prop} (h : ∀ a b, R a b → S a b) :
    ∀ {as : List α} {bs : List β}, All2 R as bs → All2 S as bs
  | _, _, .nil => .nil
  | _, _, .cons r rs => .cons (h _ _ r) (All2.imp h rs)

/-- Every collection and string inside a value respects `MAX_LENGTH`
(R-07-COLL-6). -/
inductive Fits : Val → Prop
  | int (n : Int) : Fits (.int n)
  | dec (u : Int) (p : Nat) : Fits (.dec u p)
  | flt (f : Fmt) (b : UInt64) : Fits (.flt f b)
  | bool (b : Bool) : Fits (.bool b)
  | lit (e : String) (o : Nat) : Fits (.lit e o)
  | record (n : String) (fvs : List (String × Val)) : (∀ p ∈ fvs, Fits p.2) → Fits (.record n fvs)
  | tagged (t : String) (p : Val) : Fits p → Fits (.tagged t p)
  | none : Fits .none
  | some (v : Val) : Fits v → Fits (.some v)
  | list (vs : List Val) : vs.length ≤ MAX_LENGTH → (∀ w ∈ vs, Fits w) → Fits (.list vs)
  | set (vs : List Val) : vs.length ≤ MAX_LENGTH → (∀ w ∈ vs, Fits w) → Fits (.set vs)
  | map (es : List (Val × Val)) : es.length ≤ MAX_LENGTH → (∀ kv ∈ es, Fits kv.1) →
      (∀ kv ∈ es, Fits kv.2) → Fits (.map es)
  | closure (f : String) (env : Val) : Fits env → Fits (.closure f env)
  | iter (src : Val) (pos : Nat) : Fits src → Fits (.iter src pos)
  | handle (h : HandleId) : Fits (.handle h)

/-- A string literal within `MAX_LENGTH` fits. -/
theorem Fits.str (s : String) (h : s.length ≤ MAX_LENGTH) : Fits (Val.str s) :=
  .list _ (by simpa [Val.str, strElems, String.length_toList] using h) fun w hw => by
    simp only [strElems, List.mem_map] at hw
    obtain ⟨c, _, rfl⟩ := hw
    exact .int _

mutual
/-- A literal `Eval` accepts fits (`Val.fitsB`). -/
theorem fitsB_fits : ∀ {v : Val}, v.fitsB = true → Fits v
  | .int _, _ => .int _
  | .dec .., _ => .dec _ _
  | .flt .., _ => .flt _ _
  | .bool _, _ => .bool _
  | .lit .., _ => .lit _ _
  | .none, _ => .none
  | .handle _, _ => .handle _
  | .record _ fvs, h => .record _ _ (fitsFields_fits (by simpa [Val.fitsB] using h))
  | .tagged _ p, h => .tagged _ _ (fitsB_fits (v := p) (by simpa [Val.fitsB] using h))
  | .some p, h => .some _ (fitsB_fits (v := p) (by simpa [Val.fitsB] using h))
  | .closure _ p, h => .closure _ _ (fitsB_fits (v := p) (by simpa [Val.fitsB] using h))
  | .iter p _, h => .iter _ _ (fitsB_fits (v := p) (by simpa [Val.fitsB] using h))
  | .list vs, h => by
      simp only [Val.fitsB, Bool.and_eq_true, decide_eq_true_eq] at h
      exact .list _ h.1 (fitsList_fits h.2)
  | .set vs, h => by
      simp only [Val.fitsB, Bool.and_eq_true, decide_eq_true_eq] at h
      exact .set _ h.1 (fitsList_fits h.2)
  | .map es, h => by
      simp only [Val.fitsB, Bool.and_eq_true, decide_eq_true_eq] at h
      exact .map _ h.1 (fitsPairs_fits h.2).1 (fitsPairs_fits h.2).2

theorem fitsFields_fits : ∀ {fvs : List (String × Val)}, Val.fitsFields fvs = true → ∀ p ∈ fvs, Fits p.2
  | [], _, _, hp => by cases hp
  | (_, v) :: fs, h, p, hp => by
      simp only [Val.fitsFields, Bool.and_eq_true] at h
      cases hp with
      | head => exact fitsB_fits h.1
      | tail _ hp => exact fitsFields_fits h.2 p hp

theorem fitsList_fits : ∀ {vs : List Val}, Val.fitsList vs = true → ∀ w ∈ vs, Fits w
  | [], _, _, hw => by cases hw
  | v :: vs, h, w, hw => by
      simp only [Val.fitsList, Bool.and_eq_true] at h
      cases hw with
      | head => exact fitsB_fits h.1
      | tail _ hw => exact fitsList_fits h.2 w hw

theorem fitsPairs_fits : ∀ {es : List (Val × Val)}, Val.fitsPairs es = true →
    (∀ kv ∈ es, Fits kv.1) ∧ (∀ kv ∈ es, Fits kv.2)
  | [], _ => ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
  | (k, v) :: es, h => by
      simp only [Val.fitsPairs, Bool.and_eq_true] at h
      have ih := fitsPairs_fits h.2
      refine ⟨fun kv hkv => ?_, fun kv hkv => ?_⟩
      · cases hkv with
        | head => exact fitsB_fits h.1.1
        | tail _ hkv => exact ih.1 kv hkv
      · cases hkv with
        | head => exact fitsB_fits h.1.2
        | tail _ hkv => exact ih.2 kv hkv
end

/-- An abstract state covers a frame: each live binding's value is admitted
by what the state knows of it. A name the state does not track is `top`. -/
def Covers (st : AState) (env : List (String × Binding)) : Prop :=
  ∀ x b v, env.lookup x = some b → b.val = some v → Conc (st.get x) v

/-- Every live binding of a frame fits. -/
def EnvFits (env : List (String × Binding)) : Prop :=
  ∀ p ∈ env, ∀ v, p.2.val = some v → Fits v

theorem EnvFits.lookup {env : List (String × Binding)} (hf : EnvFits env) {x : String} {b : Binding}
    {v : Val} (hb : env.lookup x = some b) (hv : b.val = some v) : Fits v :=
  hf _ (List.lookup_mem' hb) v hv

/-- A literal evaluates to itself, and then it fits. -/
theorem evalExpr_val {cx : Ctx} {n : Nat} {v w : Val} {s s' : St}
    (h : (ExceptT.run (evalExpr cx (n + 1) (.val v))).run s = (.ok w, s')) :
    w = v ∧ s' = s ∧ Fits v := by
  have e : evalExpr cx (n + 1) (.val v) =
      (if v.fitsB = true then (pure v : M Val) else raise .allocationFailure) := by
    rw [evalExpr]
  rw [e] at h
  split at h
  · rename_i hb; cases h; exact ⟨rfl, rfl, fitsB_fits hb⟩
  · cases h

/-- A literal never raises anything but `AllocationFailure`. -/
theorem evalExpr_val_err {cx : Ctx} {n : Nat} {v : Val} {s s' : St} {e : Signal}
    (h : (ExceptT.run (evalExpr cx (n + 1) (.val v))).run s = (.error e, s')) :
    e = .panic (.runtime .allocationFailure) := by
  have e' : evalExpr cx (n + 1) (.val v) =
      (if v.fitsB = true then (pure v : M Val) else raise .allocationFailure) := by
    rw [evalExpr]
  rw [e'] at h
  split at h
  · cases h
  · cases h; rfl

/-- R-07-COLL-6 over a run: from a frame that fits, an expression evaluates
to a value that fits. `Eval` raises `AllocationFailure` at every insertion
site past `MAX_LENGTH` and at a literal that does not fit, so this holds of
every program whose gateway results fit (`RunFits` is proved in `Fits`).
The analysis relies on it where it uses `MAX_LENGTH` as the bound of a
length (R-00-VERIFY-5). -/
def RunFits (cx : Ctx) : Prop :=
  ∀ n e s v s', EnvFits s.env →
    (ExceptT.run (evalExpr cx n e)).run s = (.ok v, s') → Fits v

theorem maxLength_eq : (MAX_LENGTH : Int) = Itv.maxLength := by
  simp [MAX_LENGTH, Itv.maxLength]

theorem get_run (s : St) : (ExceptT.run (get : M St)).run s = (.ok s, s) := rfl

theorem readVar_ok {x : String} {s s' : St} {v : Val}
    (h : (ExceptT.run (readVar x)).run s = (.ok v, s')) :
    ∃ b, s.env.lookup x = some b ∧ b.val = some v := by
  unfold readVar at h
  obtain ⟨b, s1, hb, h⟩ := bind_ok h
  unfold lookup at hb
  obtain ⟨st0, s0, hg, hb⟩ := bind_ok hb
  rw [get_run] at hg
  cases hg
  refine ⟨b, ?_, ?_⟩
  · split at hb
    · cases hb; assumption
    · cases hb
  · split at h
    · cases h; assumption
    · cases h

/-- The arguments of an evaluation that succeeds each succeed, with less
fuel, from a state with the same frame. -/
theorem args_ok {cx : Ctx} : ∀ {n : Nat} {es : List Expr} {s s' : St} {vs : List Val},
    (ExceptT.run (evalArgs cx n es)).run s = (.ok vs, s') →
    All2 (fun e v => ∃ m < n, ∃ s1 s2, s1.env = s.env ∧
      (ExceptT.run (evalExpr cx m e)).run s1 = (.ok v, s2)) es vs
  | 0, es, s, s', vs, h => by unfold evalArgs at h; cases h
  | n + 1, [], s, s', vs, h => by
      unfold evalArgs at h; cases h; exact .nil
  | n + 1, a :: as, s, s', vs, h => by
      unfold evalArgs at h
      obtain ⟨va, s1, ha, h⟩ := bind_ok h
      obtain ⟨vs', s2, has, h⟩ := bind_ok h
      cases h
      have e1 : s1.env = s.env := (eval_env cx n).1 a s ▸ (by rw [ha])
      refine .cons ⟨n, by omega, s, s1, rfl, ha⟩ ?_
      have := args_ok has
      refine All2.imp ?_ this
      intro e v ⟨m, hm, t1, t2, ht, hev⟩
      exact ⟨m, by omega, t1, t2, ht.trans e1, hev⟩

/-- Of the arguments of a failed evaluation, one failed with less fuel from a
state with the same frame — or the fuel ran out. -/
theorem args_err {cx : Ctx} : ∀ {n : Nat} {es : List Expr} {s s' : St} {e : Signal},
    (ExceptT.run (evalArgs cx n es)).run s = (.error e, s') →
    e = .fuel ∨ ∃ a ∈ es, ∃ m < n, ∃ s1 s2, s1.env = s.env ∧
      (ExceptT.run (evalExpr cx m a)).run s1 = (.error e, s2)
  | 0, es, s, s', e, h => by unfold evalArgs at h; cases h; exact .inl rfl
  | n + 1, [], s, s', e, h => by unfold evalArgs at h; cases h
  | n + 1, a :: as, s, s', e, h => by
      unfold evalArgs at h
      rcases bind_err h with ⟨s1, ha⟩ | ⟨va, s1, ha, h⟩
      · exact .inr ⟨a, List.mem_cons_self, n, by omega, s, s1, rfl, ha⟩
      · have e1 : s1.env = s.env := (eval_env cx n).1 a s ▸ (by rw [ha])
        rcases bind_err h with ⟨s2, has⟩ | ⟨vs, s2, _, h⟩
        · rcases args_err has with hf | ⟨b, hb, m, hm, t1, t2, ht, hev⟩
          · exact .inl hf
          · exact .inr ⟨b, List.mem_cons_of_mem _ hb, m, by omega, t1, t2, ht.trans e1, hev⟩
        · cases h

theorem count_coll_sound {l : Itv} {e : AVal} {va v : Val} {s s' : St} (ha : Conc (.coll l e) va)
    (h : (ExceptT.run (evalPrim .count [va])).run s = (.ok v, s')) : Conc (.num l) v := by
  cases va <;> prim_cases h <;> cases ha <;> exact .int (by assumption)

theorem count_dict_sound {l : Itv} {k e : AVal} {hs : List Val} {va v : Val} {s s' : St} (ha : Conc (.dict l k e hs) va)
    (h : (ExceptT.run (evalPrim .count [va])).run s = (.ok v, s')) : Conc (.num l) v := by
  cases va <;> prim_cases h <;> cases ha <;> exact .int (by assumption)

theorem len_mem {n : Nat} (h : n ≤ MAX_LENGTH) : Itv.len.mem n := by
  have : (n : Int) ≤ Itv.maxLength := maxLength_eq ▸ (by exact_mod_cast h)
  exact Itv.mem_range (by omega) this

theorem count_fits_sound {va v : Val} {s s' : St} (hf : Fits va)
    (h : (ExceptT.run (evalPrim .count [va])).run s = (.ok v, s')) : Conc (.num .len) v := by
  cases va <;> prim_cases h <;> cases hf <;> exact .int (len_mem (by assumption))

/-- An argument evaluated with less fuel from a state with the same frame. -/
def ArgRun (cx : Ctx) (n : Nat) (s : St) (e : Expr) (v : Val) : Prop :=
  ∃ m < n, ∃ s1 s2, s1.env = s.env ∧ (ExceptT.run (evalExpr cx m e)).run s1 = (.ok v, s2)

theorem one_arg {cx : Ctx} {n : Nat} {a : Expr} {s s1 : St} {vs : List Val}
    (h : (ExceptT.run (evalArgs cx n [a])).run s = (.ok vs, s1)) :
    ∃ va, vs = [va] ∧ ArgRun cx n s a va := by
  have := args_ok h
  cases this with
  | cons ha t => cases t with
    | nil => exact ⟨_, rfl, ha⟩

theorem two_args {cx : Ctx} {n : Nat} {a b : Expr} {s s1 : St} {vs : List Val}
    (h : (ExceptT.run (evalArgs cx n [a, b])).run s = (.ok vs, s1)) :
    ∃ va vb, vs = [va, vb] ∧ ArgRun cx n s a va ∧ ArgRun cx n s b vb := by
  have := args_ok h
  cases this with
  | cons ha t => cases t with
    | cons hb t => cases t with
      | nil => exact ⟨_, _, rfl, ha, hb⟩

theorem notA_sound {x : AVal} {va v : Val} (ca : Conc x va) (h : ∃ b, va = .bool b ∧ v = .bool (!b)) :
    Conc (notA x) v := by
  obtain ⟨b, rfl, rfl⟩ := h
  cases x <;> simp only [notA] <;> first | exact .top _ | (cases ca; exact .bool _)

theorem andA_sound {x y : AVal} {va v : Val} (ca : Conc x va)
    (h : (va = .bool false ∧ v = .bool false) ∨ (va = .bool true ∧ Conc y v)) : Conc (andA x y) v := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, cy⟩
  · unfold andA
    split
    · exact .bool _
    · exact .bool _
    · cases ca
    · exact .top _
  · unfold andA
    split
    · cases ca
    · cases cy; exact .bool _
    · cases cy; exact .bool _
    · exact .top _

theorem orA_sound {x y : AVal} {va v : Val} (ca : Conc x va)
    (h : (va = .bool true ∧ v = .bool true) ∨ (va = .bool false ∧ Conc y v)) : Conc (orA x y) v := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, cy⟩
  · unfold orA
    split
    · exact .bool _
    · exact .bool _
    · cases ca
    · exact .top _
  · unfold orA
    split
    · cases ca
    · cases cy; exact .bool _
    · cases cy; exact .bool _
    · exact .top _

theorem lookup_mem_snd {k : Val} : ∀ {es : List (Val × Val)} {v : Val}, es.lookup k = some v →
    ∃ kv ∈ es, kv.2 = v
  | [], _, h => by simp at h
  | (k', v') :: es, v, h => by
      simp only [List.lookup_cons] at h
      split at h
      · cases h; exact ⟨_, List.mem_cons_self .., rfl⟩
      · obtain ⟨kv, hkv, e⟩ := lookup_mem_snd h
        exact ⟨kv, List.mem_cons_of_mem _ hkv, e⟩

/-- **Path-condition expressions are sound.** If the abstract state covers the
frame, the pure abstract evaluation `peval` of an expression admits the value
`Eval` computes for it — so each integer result lies in the interval `peval`
gives (`Itv.mem`, via `conc_int_itv`). -/
theorem peval_sound (cx : Ctx) (st : AState) (hrf : RunFits cx) :
    ∀ n e s v s', Covers st s.env → EnvFits s.env →
      (ExceptT.run (evalExpr cx n e)).run s = (.ok v, s') → Conc (peval st e) v := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro e s v s' hc hf h
  cases n with
  | zero => unfold evalExpr at h; cases h
  | succ n =>
  -- an argument of `e`, evaluated with less fuel from a state with the same frame
  have arg : ∀ a, ∀ va, ArgRun cx n s a va →
      Conc (peval st a) va ∧ Fits va := by
    intro a va ⟨m, hm, s1, s2, he, hev⟩
    refine ⟨ih m (by omega) a s1 va s2 (he ▸ hc) (he ▸ hf) hev, ?_⟩
    exact hrf m a s1 va s2 (he ▸ hf) hev
  unfold peval
  split
  · obtain ⟨rfl, -, -⟩ := evalExpr_val h; exact conc_avalOf _
  · rename_i x
    unfold evalExpr at h
    obtain ⟨b, hb, hv⟩ := readVar_ok h
    exact hc x b v hb hv
  all_goals first
    | exact .top _
    | skip
  -- `add`, `sub`, `mul`: two arguments
  iterate 3
    · rename_i a b
      rw [evalExpr_prim (by decide) (by decide)] at h
      obtain ⟨vs, s1, hargs, hp⟩ := bind_ok h
      obtain ⟨va, vb, rfl, ra, rb⟩ := two_args hargs
      have ca := (arg a va ra).1
      have cb := (arg b vb rb).1
      first
        | exact add_sound ca cb hp
        | exact sub_sound ca cb hp
        | exact mul_sound ca cb hp
  -- `neg`
  · rename_i a
    rw [evalExpr_prim (by decide) (by decide)] at h
    obtain ⟨vs, s1, hargs, hp⟩ := bind_ok h
    obtain ⟨va, rfl, ra⟩ := one_arg hargs
    exact neg_sound (arg a va ra).1 hp
  -- `ipow`: the power of the operands' intervals, its exponent non-negative (finding #991)
  · rename_i a b
    rw [evalExpr_prim (by decide) (by decide)] at h
    obtain ⟨vs, s1, hargs, hp⟩ := bind_ok h
    obtain ⟨va, vb, rfl, ra, rb⟩ := two_args hargs
    exact ipow_peval_sound (arg a va ra).1 (arg b vb rb).1 hp
  -- `quot` by a positive literal: the quotients of the dividend's bounds (finding #996)
  · rename_i a c
    rw [evalExpr_prim (by decide) (by decide)] at h
    obtain ⟨vs, s1, hargs, hp⟩ := bind_ok h
    obtain ⟨va, vb, rfl, ra, rb⟩ := two_args hargs
    have hvb : vb = .int c := by
      obtain ⟨m, hm, s3, s4, he, hev⟩ := rb
      cases m with
      | zero => rw [evalExpr] at hev; cases hev
      | succ m' => exact (evalExpr_val hev).1
    subst hvb
    exact quot_peval_sound (arg a va ra).1 hp
  -- `rem` of two integers known exactly: that remainder (finding #996)
  · rename_i a b
    rw [evalExpr_prim (by decide) (by decide)] at h
    obtain ⟨vs, s1, hargs, hp⟩ := bind_ok h
    obtain ⟨va, vb, rfl, ra, rb⟩ := two_args hargs
    exact rem_peval_sound (arg a va ra).1 (arg b vb rb).1 hp
  -- `count`: the length the abstraction tracks, else `MAX_LENGTH`
  · rename_i a
    rw [evalExpr_prim (by decide) (by decide)] at h
    obtain ⟨vs, s1, hargs, hp⟩ := bind_ok h
    obtain ⟨va, rfl, ra⟩ := one_arg hargs
    obtain ⟨ca, fa⟩ := arg a va ra
    split
    · rename_i l el heq
      rw [heq] at ca
      exact count_coll_sound ca hp
    · rename_i l k el heq
      rw [heq] at ca
      exact count_dict_sound ca hp
    · exact count_fits_sound fa hp
  -- On successful reads the collection abstraction already covers the returned value.
  · rename_i a k
    rw [evalExpr_prim (by decide) (by decide)] at h
    obtain ⟨vs, s1, hargs, hp⟩ := bind_ok h
    obtain ⟨va, vk, rfl, ra, _⟩ := two_args hargs
    have ca := (arg a va ra).1
    split
    · rename_i l ka vabs ks heq
      rw [heq] at ca
      cases ca with
      | dict _ _ hv _ =>
        simp only [evalPrim] at hp
        split at hp
        · rename_i w hw
          simp only [run_pure] at hp
          cases hp
          obtain ⟨kv, hm, rfl⟩ := lookup_mem_snd hw
          exact hv kv hm
        · cases hp
    · exact .top _
  · rename_i a i
    rw [evalExpr_prim (by decide) (by decide)] at h
    obtain ⟨vs, s1, hargs, hp⟩ := bind_ok h
    obtain ⟨va, vi, rfl, ra, _⟩ := two_args hargs
    have ca := (arg a va ra).1
    split
    · rename_i l el heq
      rw [heq] at ca
      cases ca with
      | list _ he =>
        cases vi <;> simp only [evalPrim, run_throw, stuck, raise] at hp <;> (try cases hp)
        split at hp
        · cases hp; rename_i k hk
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hk
          obtain ⟨j, _, hj⟩ := hk
          exact he _ (List.mem_of_getElem? hj)
        · cases hp
      | set _ _ | iter _ => simp only [evalPrim, stuck] at hp; cases vi <;> cases hp
    · exact .top _
  -- `not`, `and`, `or` over Booleans known exactly (finding #1329)
  · rename_i a
    rw [evalExpr_prim (by decide) (by decide)] at h
    obtain ⟨vs, s1, hargs, hp⟩ := bind_ok h
    obtain ⟨va, rfl, ra⟩ := one_arg hargs
    have ca := (arg a va ra).1
    cases va <;> prim_cases hp
    exact notA_sound ca ⟨_, rfl, rfl⟩
  · rename_i a b
    rw [evalExpr] at h
    obtain ⟨va, s3, ha, h⟩ := bind_ok h
    have e3 : s3.env = s.env := by have := (eval_env cx n).1 a s; rw [ha] at this; exact this
    have ca := ih n (by omega) a s va s3 hc hf ha
    refine andA_sound ca ?_
    cases va <;> (try simp only at h) <;> first
      | (rename_i bb; cases bb
         · cases h; exact .inl ⟨rfl, rfl⟩
         · exact .inr ⟨rfl, ih n (by omega) b s3 v s' (e3 ▸ hc) (e3 ▸ hf) h⟩)
      | (exfalso; cases h)
  · rename_i a b
    rw [evalExpr] at h
    obtain ⟨va, s3, ha, h⟩ := bind_ok h
    have e3 : s3.env = s.env := by have := (eval_env cx n).1 a s; rw [ha] at this; exact this
    have ca := ih n (by omega) a s va s3 hc hf ha
    refine orA_sound ca ?_
    cases va <;> (try simp only at h) <;> first
      | (rename_i bb; cases bb
         · exact .inr ⟨rfl, ih n (by omega) b s3 v s' (e3 ▸ hc) (e3 ▸ hf) h⟩
         · cases h; exact .inl ⟨rfl, rfl⟩)
      | (exfalso; cases h)
  -- a field of a record: the record's abstraction admits it (R-07-IMMUT-1)
  · rename_i r f
    rw [evalExpr] at h
    obtain ⟨w, s1, h1, h2⟩ := bind_ok h
    have cr := ih n (by omega) r s w s1 hc hf h1
    cases w with
    | record nm fvs =>
        simp only at h2
        split at h2
        · rename_i u hu
          cases h2
          split
          · rename_i fs heq
            rw [heq] at cr
            cases cr with
            | record _ hcf =>
                obtain ⟨a, ha, hca⟩ := hcf.lookup f _ hu
                rw [ha]
                exact hca
          · exact .top _
        · cases h2
    | _ => cases h2
  -- a proof-mode opaque term (finding #910): the interpreter is stuck on it
  all_goals exact (evalExpr_opaque_ok h).elim

/-- The primitives of the arithmetic fragment: exact arithmetic, `count`,
`midpoint`, comparison and `not`. -/
def arithOps : List Prim := [.add, .sub, .mul, .neg, .quot, .rem, .midpoint, .count,
  .eq, .ne, .lt, .le, .not]

theorem count_sound {a r : AVal} {pos : Bool} {va v : Val} {s s' : St}
    (ha : Conc a va) (hf : Fits va) (hr : aprim .count [a] pos = .ok r)
    (h : (ExceptT.run (evalPrim .count [va])).run s = (.ok v, s')) : Conc r v := by
  cases a <;> simp only [aprim] at hr <;> cases hr
  all_goals first | exact count_coll_sound ha h | exact count_dict_sound ha h | exact count_fits_sound hf h

/-- `aprim` is sound on the arithmetic fragment: from arguments that admit the
concrete ones, its result admits `evalPrim`'s. -/
theorem aprim_arith_sound {op : Prim} {avs : List AVal} {vs : List Val} {pos : Bool}
    {r : AVal} {v : Val} {s s' : St} (hop : op ∈ arithOps)
    (hcs : All2 (fun a w => Conc a w ∧ Fits w) avs vs) (hr : aprim op avs pos = .ok r)
    (h : (ExceptT.run (evalPrim op vs)).run s = (.ok v, s')) : Conc r v := by
  simp only [arithOps, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hcs with _ | ⟨⟨c1, f1⟩, _ | ⟨⟨c2, f2⟩, _ | ⟨_, _⟩⟩⟩ <;>
    rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact quot_sound c1 c2 hr h
    | exact rem_sound c2 hr h
    | exact count_sound c1 f1 hr h
    | (simp only [aprim] at hr; cases hr; first
        | exact .top _
        | exact arith_sound (by simp) c1 c2 (add_sound c1 c2 h) h
        | exact arith_sound (by simp) c1 c2 (sub_sound c1 c2 h) h
        | exact arith_sound (by simp) c1 c2 (mul_sound c1 c2 h) h
        | exact negA_sound c1 (neg_sound c1 h) h
        | exact midpoint_sound c1 c2 h)
    | skip

/-- The arithmetic fragment computes scalars, which fit trivially. -/
theorem arith_fits {op : Prim} {vs : List Val} {v : Val} {s s' : St} (hop : op ∈ arithOps)
    (h : (ExceptT.run (evalPrim op vs)).run s = (.ok v, s')) : Fits v := by
  unfold evalPrim at h
  split at h
  all_goals (try unfold orderResult at h)
  all_goals (try unfold grown at h)
  all_goals (repeat' split at h)
  all_goals (try simp only [run_pure, run_throw, stuck, raise] at h)
  all_goals (try cases h)
  all_goals first
    | (simp [arithOps] at hop; done)
    | (unfold fltBin; constructor)
    | constructor
  all_goals done

/-- Only `Math.quotient` (and float `/`), `Math.remainder` and decimal
`round(a / b, …)` raise `DivisionByZero`, and only on two operands. -/
theorem div0_source {op : Prim} {vs : List Val} {s s' : St}
    (h : (ExceptT.run (evalPrim op vs)).run s = (.error (.panic (.runtime .divisionByZero)), s')) :
    (op = .quot ∨ op = .rem ∨ ∃ pa pb r m, op = .roundDiv pa pb r m) ∧ ∃ va vb, vs = [va, vb] := by
  unfold evalPrim at h
  split at h
  all_goals (try unfold orderResult at h)
  all_goals (try unfold grown at h)
  all_goals (repeat' split at h)
  all_goals (try simp only [run_pure, run_throw, stuck, raise] at h)
  all_goals (try cases h)
  all_goals simp

/-- The arithmetic fragment of the core: literals, variables, and the
primitives of `arithOps`. (`and`/`or` are analysed under path conditions,
`refine`, whose soundness is the next layer.) -/
inductive Arith : Expr → Prop
  | val (v : Val) : Arith (.val v)
  | var (x : String) : Arith (.var x)
  | prim {op : Prim} {args : List Expr} : op ∈ arithOps → (∀ a ∈ args, Arith a) → Arith (.prim op args)

theorem except_bind_ok {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | ok a => exact ⟨a, rfl, h⟩
  | error e => cases h

theorem aargs_ok {fc : PCx} {st : AState} : ∀ {args : List Expr} {avs : List AVal},
    aargs fc st args = .ok avs → All2 (fun e r => aexpr fc st e = .ok r) args avs
  | [], avs, h => by
      rw [aargs] at h; cases h; exact .nil
  | e :: es, avs, h => by
      rw [aargs] at h
      obtain ⟨r, hr, h⟩ := except_bind_ok h
      obtain ⟨rs, hrs, h⟩ := except_bind_ok h
      cases h
      exact .cons hr (aargs_ok hrs)

theorem All2.mem_left {R : α → β → Prop} : ∀ {as : List α} {bs : List β}, All2 R as bs →
    ∀ a ∈ as, ∃ b, R a b
  | _, _, .nil, _, h => by cases h
  | _, _, .cons r rs, a, h => by
      cases h with
      | head => exact ⟨_, r⟩
      | tail _ h => exact All2.mem_left rs a h

theorem All2.zip {P : γ → α → Prop} {Q : γ → β → Prop} {R : α → β → Prop} :
    ∀ {cs : List γ} {as : List α} {bs : List β}, All2 P cs as → All2 Q cs bs →
      (∀ c ∈ cs, ∀ a b, P c a → Q c b → R a b) → All2 R as bs
  | _, _, _, .nil, .nil, _ => .nil
  | _, _, _, .cons p ps, .cons q qs, h =>
      .cons (h _ List.mem_cons_self _ _ p q)
        (All2.zip ps qs fun c hc => h c (List.mem_cons_of_mem _ hc))

theorem readVar_err {x : String} {s s' : St} {e : Signal}
    (h : (ExceptT.run (readVar x)).run s = (.error e, s')) : ∃ m, e = .stuck m := by
  unfold readVar at h
  rcases bind_err h with ⟨s1, hb⟩ | ⟨b, s1, _, h⟩
  · unfold lookup at hb
    rcases bind_err hb with ⟨s0, hg⟩ | ⟨st0, s0, _, hb⟩
    · rw [get_run] at hg; cases hg
    · split at hb
      · cases hb
      · cases hb; exact ⟨_, rfl⟩
  · split at h
    · cases h
    · cases h; exact ⟨_, rfl⟩

/-- A literal's abstraction (a closure literal also has its creation proven, #450). -/
theorem aexpr_val_ok {fc : PCx} {st : AState} {v : Val} {r : AVal} (h : aexpr fc st (.val v) = .ok r) :
    r = avalOf v := by
  unfold aexpr at h
  cases v
  all_goals simp only [bind, Except.bind, pure, Except.pure] at h
  all_goals try (cases h; rfl)
  split at h
  · cases h
  · cases h; rfl

theorem not_and_or_of_arith {op : Prim} (hop : op ∈ arithOps) : op ≠ .and ∧ op ≠ .or := by
  constructor <;> (intro h; subst h; simp [arithOps] at hop)

/-- Operations that do not use the literal operand agree with `aprim`. -/
theorem aprimK_plain {op : Prim} {avs : List AVal} {pos : Bool} {lit leading : Option Val}
    (h1 : op ≠ .mapAt) (h2 : op ≠ .insert) (h3 : op ≠ .get) (h4 : op ≠ .concat) :
    aprimK op avs pos lit leading = aprim op avs pos := by
  have hk : keyedAt op avs lit = none := by unfold keyedAt; split <;> simp_all
  have hr : ∀ r, literalResult op avs lit leading r = r := by intro r; unfold literalResult; split <;> simp_all
  simp only [aprimK, hk, hr]
  cases aprim op avs pos <;> rfl

theorem aprimK_arith {op : Prim} {avs : List AVal} {pos : Bool} {lit leading : Option Val} (hop : op ∈ arithOps) :
    aprimK op avs pos lit leading = aprim op avs pos :=
  aprimK_plain (by intro h; subst h; simp [arithOps] at hop) (by intro h; subst h; simp [arithOps] at hop)
    (by intro h; subst h; simp [arithOps] at hop)
    (by intro h; subst h; simp [arithOps] at hop)

/-- **The analysis of an arithmetic expression is sound.** If the abstract
state covers the frame and `aexpr` accepts the expression with result `r`,
then the value `Eval` computes is admitted by `r` (for an integer, it lies in
`r.itv`) and fits. -/
theorem aexpr_sound (cx : Ctx) (fc : PCx) (st : AState) (hfs : fc.fs = []) :
    ∀ n e s v s' r, Arith e → Covers st s.env → EnvFits s.env →
      aexpr fc st e = .ok r →
      (ExceptT.run (evalExpr cx n e)).run s = (.ok v, s') → Conc r v ∧ Fits v := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro e s v s' r ha hc hf hr h
  cases n with
  | zero => unfold evalExpr at h; cases h
  | succ n =>
  cases ha with
  | val v0 =>
      cases aexpr_val_ok hr
      obtain ⟨rfl, -, hfit⟩ := evalExpr_val h
      exact ⟨conc_avalOf _, hfit⟩
  | var x =>
      rw [aexpr] at hr; cases hr
      unfold evalExpr at h
      obtain ⟨b, hb, hv⟩ := readVar_ok h
      exact ⟨hc x b v hb hv, hf.lookup hb hv⟩
  | prim hop hargs =>
      obtain ⟨h1, h2⟩ := not_and_or_of_arith hop
      obtain ⟨avs, r0, havs, hr0, rfl⟩ := aexpr_prim_ok h1 h2 hr
      rw [aprimK_arith hop] at hr0
      simp only [hfs, relMeetC, List.isEmpty_nil, Bool.not_true, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte]
      rw [evalExpr_prim h1 h2] at h
      obtain ⟨vs, s1, hvs, hp⟩ := bind_ok h
      have C : All2 (fun a w => Conc a w ∧ Fits w) avs vs :=
        All2.zip (aargs_ok havs) (args_ok hvs) fun a ha ra w hra ⟨m, hm, t1, t2, ht, hev⟩ =>
          ih m (by omega) a t1 w t2 ra (hargs a ha) (ht ▸ hc) (ht ▸ hf) hra hev
      exact ⟨aprim_arith_sound hop C hr0 hp, arith_fits hop hp⟩

/-- **Obligation 3 over expressions.** An arithmetic expression the analysis
accepts never raises `DivisionByZero` in a covered frame: every divisor it
evaluates was proven non-zero. -/
theorem aexpr_no_div0 (cx : Ctx) (fc : PCx) (st : AState) (hfs : fc.fs = []) :
    ∀ n e s s' r, Arith e → Covers st s.env → EnvFits s.env →
      aexpr fc st e = .ok r →
      (ExceptT.run (evalExpr cx n e)).run s ≠ (.error (.panic (.runtime .divisionByZero)), s') := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro e s s' r ha hc hf hr h
  cases n with
  | zero => unfold evalExpr at h; cases h
  | succ n =>
  cases ha with
  | val v0 => cases evalExpr_val_err h
  | var x =>
      unfold evalExpr at h
      obtain ⟨m, hm⟩ := readVar_err h
      cases hm
  | prim hop hargs =>
      obtain ⟨h1, h2⟩ := not_and_or_of_arith hop
      obtain ⟨avs, r0, havs, hr, -⟩ := aexpr_prim_ok h1 h2 hr
      rw [aprimK_arith hop] at hr
      rw [evalExpr_prim h1 h2] at h
      rcases bind_err h with ⟨s1, hvs⟩ | ⟨vs, s1, hvs, hp⟩
      · -- an argument raised it
        rcases args_err hvs with hfuel | ⟨a, ha, m, hm, t1, t2, ht, hev⟩
        · cases hfuel
        · obtain ⟨ra, hra⟩ := All2.mem_left (aargs_ok havs) a ha
          exact ih m (by omega) a t1 t2 ra (hargs a ha) (ht ▸ hc) (ht ▸ hf) hra hev
      · -- the primitive raised it: a quotient or remainder, by a proven divisor
        have C : All2 (fun a w => Conc a w ∧ Fits w) avs vs :=
          All2.zip (aargs_ok havs) (args_ok hvs) fun a ha ra w hra ⟨m, hm, t1, t2, ht, hev⟩ =>
            aexpr_sound cx fc st hfs m a t1 w t2 ra (hargs a ha) (ht ▸ hc) (ht ▸ hf) hra hev
        obtain ⟨hq, va, vb, rfl⟩ := div0_source hp
        rcases C with _ | ⟨_, _ | ⟨⟨c2, _⟩, _ | _⟩⟩
        rcases hq with rfl | rfl | ⟨pa, pb, r, m, rfl⟩
        · exact quot_no_div0 c2 hr hp
        · exact rem_no_div0 c2 hr hp
        · exact roundDiv_no_div0 c2 hr hp

end Core
