/-
Featherweight Brava — relational runs (towards T5 and T6).

`Sim K R x y`: run `x` and `y` from two states related by `K.S`; if the first
run's completion is *good* (`K.G` on its signal, every value good), the second
ends with a related completion (`R` on values, `K.E` on signals) in a related
state. T3 compares two runs of the same text under two oracles; T5 and T6
compare two runs of different texts, fuels or states, so the relation is a
parameter and the rules below are proved once.

A completion that is not good (a stuck state, fuel exhaustion, and for T6 a
`ForeignFault`) promises nothing: the theorems are refinements, stated for runs
of the first computation that end well.
-/
import Featherweight.Hoare

namespace Core

theorem run_bind_eq {α β : Type} (x : M α) (f : α → M β) (s : St) :
    (ExceptT.run (x >>= f)).run s = (match (ExceptT.run x).run s with
      | (.ok a, s1) => (ExceptT.run (f a)).run s1
      | (.error e, s1) => (.error e, s1)) := by
  simp only [ExceptT.run_bind, StateT.run_bind]
  rcases h : (ExceptT.run x).run s with ⟨r, s1⟩
  cases r <;> rfl


theorem attempt_runR {α : Type} (x : M α) (s : St) :
    (ExceptT.run (attempt x)).run s = (.ok ((ExceptT.run x).run s).1, ((ExceptT.run x).run s).2) := by
  have hs : Hoare (· = s) x (fun a s' => (ExceptT.run x).run s = (.ok a, s'))
      (fun e s' => (ExceptT.run x).run s = (.error e, s')) := by
    intro s0 h0; subst h0
    generalize hp : (ExceptT.run x).run s0 = p
    obtain ⟨r, s'⟩ := p
    cases r <;> rfl
  have := Hoare.attempt' (P := (· = s)) (E := fun _ _ => False)
    (Q := fun r s' => (ExceptT.run x).run s = (r, s')) hs s rfl
  revert this
  generalize (ExceptT.run (attempt x)).run s = p
  obtain ⟨q, s'⟩ := p
  cases q with
  | ok r => intro h; simp only [Post] at h; rw [h]
  | error e => intro h; exact h.elim

/-- The relations a relational run is stated over. -/
structure RelK where
  /-- Good signals: the first run's completions the relation speaks about. -/
  G : Signal → Prop
  /-- Related states. -/
  S : St → St → Prop
  /-- Related signals, given the two end states (T5 relates a `return` to what the
  frame holds when the call catches it). -/
  E : Signal → Signal → St → St → Prop

def GoodR (G : Signal → Prop) : Except Signal α → Prop
  | .ok _ => True
  | .error e => G e

def ResR (R : α → β → Prop) (E : Signal → Signal → Prop) : Except Signal α → Except Signal β → Prop
  | .ok a, .ok b => R a b
  | .error e, .error e' => E e e'
  | _, _ => False

/-- One pair of starting states. -/
def SimAt (K : RelK) (R : α → β → Prop) (s0 s : St) (x : M α) (y : M β) : Prop :=
  GoodR K.G ((ExceptT.run x).run s0).1 →
    ResR R (fun e e' => K.E e e' ((ExceptT.run x).run s0).2 ((ExceptT.run y).run s).2)
      ((ExceptT.run x).run s0).1 ((ExceptT.run y).run s).1 ∧
      K.S ((ExceptT.run x).run s0).2 ((ExceptT.run y).run s).2

def Sim (K : RelK) (R : α → β → Prop) (x : M α) (y : M β) : Prop :=
  ∀ s0 s, K.S s0 s → SimAt K R s0 s x y

/-- `x` never ends well. -/
def Bad (G : Signal → Prop) (x : M α) : Prop := ∀ s, ¬ GoodR G ((ExceptT.run x).run s).1

/-- A computation that neither reads nor changes the state. -/
def Const (x : M α) (r : Except Signal α) : Prop := ∀ s, (ExceptT.run x).run s = (r, s)

namespace Sim

variable {K : RelK}

theorem ofBad {x : M α} {y : M β} {R : α → β → Prop} (h : Bad K.G x) : Sim K R x y :=
  fun s0 _ _ hg => (h s0 hg).elim

theorem pure' {a : α} {b : β} {R : α → β → Prop} (h : R a b) : Sim K R (pure a) (pure b) :=
  fun _ _ hs _ => ⟨h, hs⟩

theorem throw' {e e' : Signal} {R : α → β → Prop} (h : ∀ s0 s, K.S s0 s → K.G e → K.E e e' s0 s) :
    Sim K R (throw e : M α) (throw e' : M β) :=
  fun s0 s hs hg => ⟨h s0 s hs hg, hs⟩

theorem bind' {x : M α} {y : M β} {f : α → M γ} {g : β → M δ} {R : α → β → Prop}
    {R' : γ → δ → Prop} (hx : Sim K R x y) (hf : ∀ a b, R a b → Sim K R' (f a) (g b)) :
    Sim K R' (x >>= f) (y >>= g) := by
  intro s0 s hs
  unfold SimAt
  rw [run_bind_eq, run_bind_eq]
  have h := hx s0 s hs
  unfold SimAt at h
  revert h
  generalize (ExceptT.run x).run s0 = p
  generalize (ExceptT.run y).run s = q
  obtain ⟨r, s1⟩ := p
  obtain ⟨r', t1⟩ := q
  intro h hg
  cases r with
  | ok a =>
      obtain ⟨hr, hs1⟩ := h trivial
      cases r' with
      | ok b => exact hf a b hr s1 t1 hs1 hg
      | error _ => exact hr.elim
  | error e =>
      obtain ⟨hr, hs1⟩ := h hg
      cases r' with
      | ok _ => exact hr.elim
      | error e' => exact ⟨hr, hs1⟩

theorem map' {x : M α} {y : M β} {f : α → γ} {g : β → δ} {R : α → β → Prop} {R' : γ → δ → Prop}
    (hx : Sim K R x y) (h : ∀ a b, R a b → R' (f a) (g b)) : Sim K R' (f <$> x) (g <$> y) := by
  simp only [← bind_pure_comp]
  exact bind' hx fun a b hab => pure' (h a b hab)

theorem getBind {f : St → M α} {g : St → M β} {R : α → β → Prop}
    (h : ∀ s0 s, K.S s0 s → SimAt K R s0 s (f s0) (g s)) : Sim K R (get >>= f) (get >>= g) :=
  fun s0 s hs => h s0 s hs

theorem ofConst {x : M α} {y : M β} {r : Except Signal α} {r' : Except Signal β} {R : α → β → Prop}
    (hx : Const x r) (hy : Const y r')
    (h : ∀ s0 s, K.S s0 s → GoodR K.G r → ResR R (fun e e' => K.E e e' s0 s) r r') : Sim K R x y := by
  intro s0 s hs
  unfold SimAt
  rw [hx s0, hy s]
  exact fun hg => ⟨h s0 s hs hg, hs⟩

theorem modify' {f g : St → St} (h : ∀ s0 s, K.S s0 s → K.S (f s0) (g s)) :
    Sim K (fun (_ : PUnit) (_ : PUnit) => True) (modify f : M PUnit) (modify g) :=
  fun s0 s hs _ => ⟨trivial, h s0 s hs⟩

theorem liftExcept' {r : Except Signal α} {r' : Except Signal β} {R : α → β → Prop}
    (h : ∀ s0 s, K.S s0 s → GoodR K.G r → ResR R (fun e e' => K.E e e' s0 s) r r') :
    Sim K R (liftExcept r) (liftExcept r') := by
  intro s0 s hs
  cases r <;> cases r' <;> exact fun hg => ⟨h s0 s hs hg, hs⟩

theorem liftExcept_bad {r : Except Signal α} (h : ¬ GoodR K.G r) : Bad K.G (liftExcept r) := by
  intro s; cases r <;> exact h

theorem bad_bind {x : M α} {f : α → M β} (hx : Bad K.G x) (hf : ∀ a, Bad K.G (f a)) :
    Bad K.G (x >>= f) := by
  intro s
  rw [run_bind_eq]
  have h := hx s
  revert h
  generalize (ExceptT.run x).run s = p
  obtain ⟨r, s1⟩ := p
  cases r with
  | ok a => intro _; exact hf a s1
  | error e => exact id

/-- After `attempt`: a good completion continues related; a bad one must make
the continuation bad (every use in `Eval` rethrows it, at once or after
cleaning up). -/
theorem attemptBind {x : M α} {y : M β} {f : Except Signal α → M γ} {g : Except Signal β → M δ}
    {R : α → β → Prop} {R' : γ → δ → Prop} (hx : Sim K R x y)
    (hf : ∀ r r', GoodR K.G r → Sim K R' (f r) (g r') ∨
      (∀ s0 s, K.S s0 s → ResR R (fun e e' => K.E e e' s0 s) r r' → SimAt K R' s0 s (f r) (g r')))
    (hbad : ∀ e, ¬ K.G e → Bad K.G (f (.error e))) :
    Sim K R' (attempt x >>= f) (attempt y >>= g) := by
  intro s0 s hs
  unfold SimAt
  rw [run_bind_eq, run_bind_eq, attempt_runR, attempt_runR]
  dsimp only
  have h := hx s0 s hs
  unfold SimAt at h
  revert h
  generalize (ExceptT.run x).run s0 = p
  generalize (ExceptT.run y).run s = q
  obtain ⟨r, s1⟩ := p
  obtain ⟨r', t1⟩ := q
  intro h hg
  by_cases hr : GoodR K.G r
  · obtain ⟨hres, hs1⟩ := h hr
    rcases hf r r' hr with hf' | hf'
    · exact hf' s1 t1 hs1 hg
    · exact hf' s1 t1 hs1 hres hg
  · cases r with
    | ok _ => exact (hr trivial).elim
    | error e => exact (hbad e hr s1 hg).elim

theorem forIn' {l : List α} {f g : α → PUnit → M (ForInStep PUnit)}
    (hf : ∀ a ∈ l, Sim K (· = ·) (f a ⟨⟩) (g a ⟨⟩)) :
    Sim K (· = ·) (forIn l ⟨⟩ f) (forIn l ⟨⟩ g) := by
  induction l with
  | nil => exact pure' rfl
  | cons a l ih =>
      rw [List.forIn_cons, List.forIn_cons]
      refine bind' (hf a (List.mem_cons_self ..)) fun r r' hr => ?_
      subst hr
      cases r with
      | done b => exact pure' rfl
      | yield b => exact ih fun a ha => hf a (List.mem_cons_of_mem _ ha)

theorem mapM' {l : List α} {f : α → M β} {g : α → M β}
    (hf : ∀ a ∈ l, Sim K (· = ·) (f a) (g a)) : Sim K (· = ·) (l.mapM f) (l.mapM g) := by
  induction l with
  | nil => exact pure' rfl
  | cons a l ih =>
      simp only [List.mapM_cons]
      exact bind' (hf a (List.mem_cons_self ..)) fun b b' hb =>
        bind' (ih fun a ha => hf a (List.mem_cons_of_mem _ ha)) fun bs bs' hbs => pure' (by rw [hb, hbs])

/-- Weaken the value relation. -/
theorem mono {x : M α} {y : M β} {R R' : α → β → Prop} (h : Sim K R x y)
    (hR : ∀ a b, R a b → R' a b) : Sim K R' x y := by
  intro s0 s hs hg
  obtain ⟨h1, h2⟩ := h s0 s hs hg
  refine ⟨?_, h2⟩
  revert h1
  generalize ((ExceptT.run x).run s0).1 = r
  generalize ((ExceptT.run y).run s).1 = r'
  cases r <;> cases r' <;> first | exact hR _ _ | exact id | exact False.elim

end Sim

/-! ## Computations that neither read nor change the state -/

namespace Const

theorem pure' (a : α) : Const (pure a : M α) (.ok a) := fun _ => rfl
theorem throw' (e : Signal) : Const (throw e : M α) (.error e) := fun _ => rfl

theorem bind' {x : M α} {f : α → M β} {r : Except Signal α} (hx : Const x r)
    {k : α → Except Signal β} (hf : ∀ a, Const (f a) (k a)) :
    Const (x >>= f) (match r with | .ok a => k a | .error e => .error e) := by
  intro s
  rw [run_bind_eq, hx s]
  cases r with
  | ok a => exact hf a s
  | error e => rfl

/-- Existential form, for automation. -/
def Is (x : M α) : Prop := ∃ r, Const x r

theorem Is.pure' (a : α) : Is (pure a : M α) := ⟨_, Const.pure' a⟩
theorem Is.throw' (e : Signal) : Is (throw e : M α) := ⟨_, Const.throw' e⟩

theorem Is.bind' {x : M α} {f : α → M β} (hx : Is x) (hf : ∀ a, Is (f a)) : Is (x >>= f) := by
  obtain ⟨r, hr⟩ := hx
  refine ⟨match r with | .ok a => Classical.choose (hf a) | .error e => .error e, ?_⟩
  exact Const.bind' hr fun a => Classical.choose_spec (hf a)

theorem Is.map' {x : M α} {f : α → β} (hx : Is x) : Is (f <$> x) := by
  rw [← bind_pure_comp]; exact Is.bind' hx fun _ => Is.pure' _

theorem Is.mapM' {f : α → M β} (hf : ∀ a, Is (f a)) : ∀ l : List α, Is (l.mapM f)
  | [] => Is.pure' _
  | a :: l => by
      simp only [List.mapM_cons]
      exact Is.bind' (hf a) fun b => Is.bind' (Is.mapM' hf l) fun _ => Is.pure' _

theorem Is.forIn' {l : List α} {f : α → PUnit → M (ForInStep PUnit)} (hf : ∀ a, Is (f a ⟨⟩)) :
    Is (forIn l ⟨⟩ f) := by
  induction l with
  | nil => exact Is.pure' _
  | cons a l ih =>
      simp only [List.forIn_cons]
      refine Is.bind' (hf a) fun r => ?_
      cases r with
      | done b => exact Is.pure' _
      | yield b => exact ih

end Const

macro "constp" : tactic => `(tactic| repeat' (first
  | exact Const.Is.pure' _
  | exact Const.Is.throw' _
  | refine Const.Is.bind' ?_ (fun _ => ?_)
  | apply Const.Is.map'
  | apply Const.Is.mapM'
  | (apply Const.Is.forIn'; intro _)
  | (dsimp only; done)
  | (intro _)
  | (unfold stuck)
  | (unfold raise)
  | split
  | (dsimp only)))

theorem conform_const (t : Ty) (v : Val) : Const.Is (conform t v) := conform_sl t v
theorem conformFields_const (fts : List (String × Ty)) (fvs : List (String × Val)) :
    Const.Is (conformFields fts fvs) := conformFields_sl fts fvs
theorem conformMember_const (tag : String) (p : Val) (ms : List (String × Ty)) :
    Const.Is (conformMember tag p ms) := conformMember_sl tag p ms

theorem evalPrim_const (op : Prim) (vs : List Val) : Const.Is (evalPrim op vs) := by
  unfold evalPrim
  split <;> (try unfold orderResult) <;> (try unfold grown) <;> constp

theorem findFn_const (cx : Ctx) (f : String) : Const.Is (findFn cx f) := by
  unfold findFn; constp

theorem checkFx_const (cx : Ctx) (f : String) (i : Bool) (c : FnPanics) : Const.Is (checkFx cx f i c) := by
  unfold checkFx; constp

theorem checkModes_const (fn : Fn) (args : List Arg) : Const.Is (checkModes fn args) := by
  unfold checkModes
  constp

/-- A constant computation relates to itself, under any relation reflexive on its completion. -/
theorem Sim.ofIs {K : RelK} {x : M α} (hx : Const.Is x)
    (h : ∀ r : Except Signal α, ∀ s0 s, K.S s0 s → GoodR K.G r →
      ResR (fun a b : α => a = b) (fun e e' => K.E e e' s0 s) r r) :
    Sim K (fun a b : α => a = b) x x := by
  obtain ⟨r, hr⟩ := hx
  exact Sim.ofConst hr hr (h r)

end Core
