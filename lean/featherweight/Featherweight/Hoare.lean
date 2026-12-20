/-
Featherweight Brava — a Hoare logic for the machine monad (towards T7).

`Hoare P x Q E`: from a state satisfying `P`, the computation `x` ends
normally with a value `a` and a state satisfying `Q a`, or abruptly with a
signal `e` and a state satisfying `E e`. Fuel exhaustion is a signal like
any other, so every run is covered.

The invariants of the soundness proofs (every value fits `MAX_LENGTH`; the
abstract state covers the frame; …) are proved construct by construct with
the rules below, instead of by unfolding runs of `Eval` by hand.
-/
import Featherweight.Eval

namespace Core

/-- What a run ends in, against a postcondition on values and one on signals. -/
def Post (Q : α → St → Prop) (E : Signal → St → Prop) : Except Signal α × St → Prop
  | (.ok a, s) => Q a s
  | (.error e, s) => E e s

def Hoare (P : St → Prop) (x : M α) (Q : α → St → Prop) (E : Signal → St → Prop) : Prop :=
  ∀ s, P s → Post Q E ((ExceptT.run x).run s)

namespace Hoare

variable {P P' : St → Prop} {Q Q' : α → St → Prop} {E E' : Signal → St → Prop}

theorem pure' {a : α} (h : ∀ s, P s → Q a s) : Hoare P (pure a : M α) Q E := fun s hs => h s hs

theorem throw' {e : Signal} (h : ∀ s, P s → E e s) : Hoare P (throw e : M α) Q E :=
  fun s hs => h s hs

theorem stuck' {msg : String} (h : ∀ s, P s → E (.stuck msg) s) : Hoare P (stuck msg : M α) Q E :=
  fun s hs => h s hs

theorem raise' {g : Catalogue} (h : ∀ s, P s → E (.panic (.runtime g)) s) :
    Hoare P (raise g : M α) Q E := fun s hs => h s hs

theorem bind' {x : M α} {f : α → M β} {R : α → St → Prop} {Q : β → St → Prop}
    (hx : Hoare P x R E) (hf : ∀ a, Hoare (R a) (f a) Q E) : Hoare P (x >>= f) Q E := by
  intro s hs
  have h := hx s hs
  simp only [ExceptT.run_bind, StateT.run_bind]
  generalize (ExceptT.run x).run s = p at h
  obtain ⟨r, s1⟩ := p
  cases r with
  | ok a => exact hf a s1 h
  | error e => exact h

theorem conseq {x : M α} (h : Hoare P x Q E) (hp : ∀ s, P' s → P s)
    (hq : ∀ a s, Q a s → Q' a s) (he : ∀ e s, E e s → E' e s) : Hoare P' x Q' E' := by
  intro s hs
  have := h s (hp s hs)
  revert this
  generalize (ExceptT.run x).run s = p
  obtain ⟨r, s1⟩ := p
  cases r <;> simp only [Post] <;> first | exact hq _ _ | exact he _ _

theorem pre {x : M α} (h : Hoare P x Q E) (hp : ∀ s, P' s → P s) : Hoare P' x Q E :=
  conseq h hp (fun _ _ q => q) (fun _ _ e => e)

theorem post {x : M α} (h : Hoare P x Q E) (hq : ∀ a s, Q a s → Q' a s) : Hoare P x Q' E :=
  conseq h (fun _ p => p) hq (fun _ _ e => e)

theorem frame {x : M α} {R : Prop} (h : Hoare P x Q E) :
    Hoare (fun s => P s ∧ R) x (fun a s => Q a s ∧ R) (fun e s => E e s ∧ R) := by
  intro s ⟨hs, hr⟩
  have := h s hs
  revert this
  generalize (ExceptT.run x).run s = p
  obtain ⟨r, s1⟩ := p
  cases r <;> simp only [Post] <;> exact fun h => ⟨h, hr⟩

/-- Carry a fact across a computation that cannot see it. -/
theorem keep {x : M α} {R : Prop} (h : Hoare P x Q E) :
    Hoare (fun s => P s ∧ R) x (fun a s => Q a s ∧ R) E :=
  conseq (frame h) (fun _ h => h) (fun _ _ h => h) (fun _ _ h => h.1)

/-- Use a fact carried in the precondition. -/
theorem assume {x : M α} {R : Prop} (h : R → Hoare P x Q E) : Hoare (fun s => P s ∧ R) x Q E :=
  fun s ⟨hs, hr⟩ => h hr s hs

/-- Use a fact carried in the precondition, and keep it there. -/
theorem withFact {x : M α} {R : Prop} (h : R → Hoare (fun s => P s ∧ R) x Q E) :
    Hoare (fun s => P s ∧ R) x Q E :=
  fun s hs => h hs.2 s hs

/-- Assume something of the starting state. -/
theorem intro {x : M α} (h : ∀ s0, P s0 → Hoare (fun s => s = s0) x Q E) : Hoare P x Q E :=
  fun s hs => h s hs s rfl

theorem get' : Hoare P (get : M St) (fun s' s => P s ∧ s' = s) E := fun _ hs => ⟨hs, rfl⟩

theorem set' {s1 : St} : Hoare P (set s1 : M PUnit) (fun _ s => s = s1) E := fun _ _ => rfl

theorem modify' {f : St → St} : Hoare P (modify f : M PUnit) (fun _ s => ∃ s0, P s0 ∧ s = f s0) E :=
  fun s hs => ⟨s, hs, rfl⟩

theorem map' {x : M α} {f : α → β} {Q : β → St → Prop} (h : Hoare P x (fun a => Q (f a)) E) :
    Hoare P (f <$> x) Q E := by
  rw [← bind_pure_comp]
  exact bind' h fun a => pure' fun _ h => h

theorem ite' {c : Prop} [Decidable c] {x y : M α} (hx : c → Hoare P x Q E) (hy : ¬c → Hoare P y Q E) :
    Hoare P (if c then x else y) Q E := by
  split
  · exact hx ‹_›
  · exact hy ‹_›

/-- Entering a call's frame (R-15-CAT-8): `StackExhausted` in the unchanged
state, or the caller's state as the value and the callee's empty frame. -/
theorem enterFrame' {Q : St → St → Prop}
    (hq : ∀ s, P s → s.stack ≠ 0 → Q s { s with env := [], stack := s.stack - 1 })
    (he : ∀ s, P s → s.stack = 0 → E (.panic (.runtime .stackExhausted)) s) :
    Hoare P enterFrame Q E := by
  intro s hs
  rw [enterFrame_run]
  by_cases h : s.stack = 0
  · simp only [h, ↓reduceIte]; exact he s hs h
  · simp only [h, ↓reduceIte]; exact hq s hs h

/-- A call's frame (R-15-CAT-8): `StackExhausted` before the frame is entered,
or the callee's part `x` from the empty frame with one call less of headroom,
its completion seen in the caller's restored frame and headroom. -/
theorem frameCall' {x : M α}
    (hx : ∀ s, P s → s.stack ≠ 0 → Hoare (· = { s with env := [], stack := s.stack - 1 }) x
      (fun a t => Q a { t with env := s.env, stack := s.stack })
      (fun e t => E e { t with env := s.env, stack := s.stack }))
    (he : ∀ s, P s → s.stack = 0 → E (.panic (.runtime .stackExhausted)) s) :
    Hoare P (frameCall x) Q E := by
  intro s hs
  rw [frameCall_run]
  by_cases h : s.stack = 0
  · simp only [h, ↓reduceIte]; exact he s hs h
  · simp only [h, ↓reduceIte]
    have := hx s hs h _ rfl
    revert this
    generalize (ExceptT.run x).run { s with env := [], stack := s.stack - 1 } = p
    obtain ⟨r, t⟩ := p
    cases r <;> exact id

/-- One release step (`releaseId`): stuck in the unchanged state on a handle that is not live;
otherwise the released state, and the answer: a return, a panic the oracle chose, or a fault. -/
theorem releaseId' {cx : Ctx} {h : HandleId} {Q : Option Panic → St → Prop}
    (hok : ∀ s, P s → s.live.contains h = true → ∀ q, ReleaseAns cx s h q → Q q (s.releasing h))
    (hfat : ∀ s, P s → s.live.contains h = true → E .fatal (s.releasing h))
    (hst : ∀ s m, P s → s.live.contains h = false → E (.stuck m) s) :
    Hoare P (releaseId cx h) Q E := by
  intro s hs
  rw [releaseId_run]
  cases hc : s.live.contains h
  · exact hst s _ hs hc
  · simp only [↓reduceIte]
    cases ho : cx.oracle releaseGw [.handle h] s.gwCalls with
    | raise g => exact hok s hs hc _ (.inr ⟨g, ho, rfl⟩)
    | foreignFault => exact hfat s hs hc
    | value _ => exact hok s hs hc _ (.inl rfl)
    | newHandle => exact hok s hs hc _ (.inl rfl)

/-- `attempt` turns the completion into a value. -/
theorem attempt' {x : M α} {Q : Except Signal α → St → Prop} (h : Hoare P x (fun a => Q (.ok a)) (fun e => Q (.error e))) :
    Hoare P (attempt x) Q E := by
  intro s hs
  have := h s hs
  show Post Q E ((Except.ok <$> (ExceptT.run x)).run s)
  rw [StateT.run_map]
  revert this
  generalize (ExceptT.run x).run s = p
  obtain ⟨r, s1⟩ := p
  cases r <;> exact id

/-- A call's unwind of its `mutable` parameters (#811): `x`, and on a panic the release of the
handles they still own. -/
theorem unwindMut' {cx : Ctx} {call : Fn → List Val → M (Option Panic)} {fn : Fn} {vs : List Val} {x : M α}
    (hx : Hoare P x Q E)
    (hp : ∀ p, Hoare (E (.panic p)) (do
        let us ← lentUnits cx.prog (fn.params.zip vs)
        throw (.panic (← releaseUnwind (relStepOf cx call) p us)) : M α) Q E) :
    Hoare P (unwindMut cx call fn vs x) Q E := by
  unfold unwindMut
  split
  · refine bind' (attempt' (Q := fun r s => match r with | .ok a => Q a s | .error e => E e s) hx)
      fun r => ?_
    cases r with
    | ok a => exact pure' fun _ h => h
    | error e =>
        cases e with
        | panic p => exact hp p
        | _ => exact throw' fun _ h => h
  · exact hx

/-- `stackMut` (#811): nothing happens with stack headroom left or with no `mutable` parameter
carrying a handle; otherwise the releases of the lent argument units run during the
`StackExhausted` unwind (`hp`). -/
theorem stackMut' {cx : Ctx} {call : Fn → List Val → M (Option Panic)} {fn : Fn} {vs : List Val}
    {P : St → Prop}
    (hp : fn.params.any (fun q => q.isMutable && q.ty.hasHandle) = true →
      Hoare (fun s => P s ∧ s.stack = 0) (do
        let p ← releaseUnwind (relStepOf cx call) (.runtime .stackExhausted)
          (lentUnitsOf cx.prog [] (fn.params.zip vs))
        throw (.panic p) : M Unit) (fun _ => P) E) :
    Hoare P (stackMut cx call fn vs) (fun _ => P) E := by
  unfold stackMut
  split
  · rename_i hc
    refine bind' get' fun st => ?_
    refine pre (P := fun s => P s ∧ st = s) ?_ fun _ h => h
    split
    · rename_i h0
      exact pre (hp hc) fun _ h => ⟨h.1, h.2 ▸ h0⟩
    · exact pure' fun _ h => h.1
  · exact pure' fun _ h => h

theorem liftExcept' {r : Except Signal α} : Hoare (fun s => Post Q E (r, s)) (liftExcept r) Q E := by
  intro s hs
  cases r <;> exact hs

/-- A `for` loop over a list with no loop state, by an invariant. -/
theorem forIn' {l : List α} {f : α → PUnit → M (ForInStep PUnit)} {I : St → Prop}
    (hf : ∀ a ∈ l, Hoare I (f a ⟨⟩) (fun _ => I) E) :
    Hoare I (forIn l ⟨⟩ f) (fun _ => I) E := by
  induction l with
  | nil => exact pure' fun _ h => h
  | cons a l ih =>
      simp only [List.forIn_cons]
      refine bind' (hf a (List.mem_cons_self ..)) fun r => ?_
      cases r with
      | done b => exact pure' fun _ h => h
      | yield b => exact ih fun a ha => hf a (List.mem_cons_of_mem _ ha)

/-- `mapM`, each result satisfying `R`; as many results as arguments. -/
theorem mapM' {l : List α} {f : α → M β} {I : St → Prop} {R : β → Prop}
    (hf : ∀ a ∈ l, Hoare I (f a) (fun b s => I s ∧ R b) E) :
    Hoare I (l.mapM f) (fun bs s => I s ∧ bs.length = l.length ∧ ∀ b ∈ bs, R b) E := by
  induction l with
  | nil => exact pure' fun _ h => ⟨h, rfl, fun _ hb => by cases hb⟩
  | cons a l ih =>
      simp only [List.mapM_cons]
      refine bind' (hf a (List.mem_cons_self ..)) fun b => ?_
      refine bind' (conseq (frame (R := R b) (ih fun a ha => hf a (List.mem_cons_of_mem _ ha)))
        (fun s h => ⟨h.1, h.2⟩) (fun _ _ h => h) (fun _ _ h => h.1)) fun bs => ?_
      exact pure' fun s ⟨⟨hs, hl, hbs⟩, hb⟩ => ⟨hs, by simp [hl], fun c hc => by
        cases hc with
        | head => exact hb
        | tail _ hc => exact hbs c hc⟩

end Hoare

end Core
