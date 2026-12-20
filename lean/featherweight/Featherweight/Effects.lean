/-
Featherweight Brava — the effect analysis is sound (R-11-FNTYPE-1 … R-11-FNTYPE-4, R-00-PURITY-5,
R-15-TRY-1).

`Fx.lean` reads each function's effects from the program text: the catchable panics it may raise
and whether it may take an oracle step. `accepts` checks that the table of them is closed under the
call graph (`summariesClosed`), a closure is created only at a function type its function's effects
fit (`closureFits`, R-11-FNTYPE-2), and a call through a function value names the effects of the
value's type, which evaluation checks against the closure's function (`Eval.checkFx`).

Here that analysis becomes a fact of every run:

* `Admits P q`: what the effects `P` admit — a logic or fatal panic (never caught, R-15-CAT-6,
  R-15-CAT-7), an ambient resource group (`StackExhausted`, `AllocationFailure`, R-15-CAT-4), a
  listed group, or a user payload whose record name is listed (any, for `P.other`);
* `FxH P x`: every panic `x` ends in is one `P` admits, and when `P` is pure the run takes no
  oracle step (the gateway log, `St.gwLog`, is unchanged, R-00-PURITY-1);
* `Effects.callFn_fx`: in a program whose effect table is closed, a call of any function ends within
  the function's effects — a fuel induction over `Eval` that relies on the closure alone;
* `Effects.callValue_fx`, `Effects.callValue_sound`: a call through a value of type `T` (one the
  program created at `T`, `WT`) ends in a panic only of a member `T` declares, an ambient group or
  an uncatchable class; and through a value of a pure type it takes no oracle step.

The one premise on the environment is the trust premise for release steps (§7, `ReleaseTrusted`):
a release panics only with an ambient group.
-/
import Featherweight.T3
import Featherweight.NoExit

namespace Core

open Core.Proof

/-! ## What a panic set admits -/

/-- The panic that propagates and is caught (`catches`, `Panic.cls` look through suppression). -/
def Panic.head : Panic → Panic
  | .located p _ _ | .suppressing p _ => p.head
  | p => p

theorem Panic.head_suppress (p q : Panic) : (p.suppress q).head = p.head := by
  cases p <;> rfl

theorem catches_head : ∀ (c : Catch) (p : Panic), catches c p.head = catches c p
  | c, .suppressing p _ | c, .located p _ _ => catches_head c p
  | _, .runtime _ => rfl
  | _, .user _ => rfl

/-- What the effects `P` admit of the panic that propagates (`Panic.head`). -/
def AdmitsH (P : PanicSet) : Panic → Prop
  | .runtime g => g.cls ≠ .resource ∨ g.ambient = true ∨ g ∈ P.groups ∨ P.other = true
  | .user v => P.other = true ∨ ∃ n fs, v = .record n fs ∧ n ∈ P.names
  | .located .. | .suppressing .. => True

/-- What the effects `P` admit: a logic or fatal panic, an ambient resource group, a listed
group, or a user payload named by `P` (any, if `P.other`). -/
def Admits (P : PanicSet) (q : Panic) : Prop := AdmitsH P q.head

@[simp] theorem Panic.head_atSite (p : Panic) (site : Option PanicSite) (present : Bool) :
    (p.atSite site present).head = p.head := by
  unfold Panic.atSite
  split <;> rfl

theorem mem_union_list {x : α} [BEq α] [LawfulBEq α] {l m : List α} :
    x ∈ l ++ m.filter (fun y => !l.contains y) ↔ x ∈ l ∨ x ∈ m := by
  constructor
  · intro h
    rcases List.mem_append.mp h with h | h
    · exact .inl h
    · exact .inr (List.mem_filter.mp h).1
  · intro h
    rcases h with h | h
    · exact List.mem_append.mpr (.inl h)
    · by_cases hl : x ∈ l
      · exact List.mem_append.mpr (.inl hl)
      · exact List.mem_append.mpr (.inr (List.mem_filter.mpr ⟨h, by simpa using hl⟩))

/-- A runtime panic every set admits: a logic or fatal group, or an ambient one. -/
def RtPanic (q : Panic) : Prop := ∃ g, q = .runtime g ∧ (g.cls ≠ .resource ∨ g.ambient = true)

namespace Admits

theorem of_head {P : PanicSet} {q : Panic} (h : RtPanic q.head) : Admits P q := by
  obtain ⟨g, hg, hc⟩ := h
  unfold Admits; rw [hg]; simp only [AdmitsH]
  rcases hc with hc | hc
  · exact .inl hc
  · exact .inr (.inl hc)

theorem of_rt {P : PanicSet} {q : Panic} (h : RtPanic q) : Admits P q := by
  obtain ⟨g, rfl, hc⟩ := h
  exact of_head ⟨g, rfl, hc⟩

theorem of_runtime {P : PanicSet} {g : Catalogue} (h : g.cls ≠ .resource ∨ g.ambient = true) :
    Admits P (.runtime g) := of_rt ⟨g, rfl, h⟩

theorem ambient {P : PanicSet} {g : Catalogue} (h : g.ambient = true) : Admits P (.runtime g) :=
  of_runtime (.inr h)

theorem head_eq {P : PanicSet} {p q : Panic} (h : q.head = p.head) (hp : Admits P p) : Admits P q := by
  unfold Admits at hp ⊢; rw [h]; exact hp

theorem mono {a b : PanicSet} {q : Panic} (hg : ∀ g ∈ a.groups, g ∈ b.groups)
    (hn : ∀ n ∈ a.names, n ∈ b.names) (ho : a.other = true → b.other = true) (h : Admits a q) :
    Admits b q := by
  unfold Admits at h ⊢
  generalize q.head = r at h ⊢
  cases r with
  | runtime g =>
      simp only [AdmitsH] at h ⊢
      rcases h with h | h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl (hg _ h)))
      · exact .inr (.inr (.inr (ho h)))
  | user v =>
      simp only [AdmitsH] at h ⊢
      rcases h with h | ⟨n, fs, rfl, hm⟩
      · exact .inl (ho h)
      · exact .inr ⟨n, fs, rfl, hn n hm⟩
  | located | suppressing => trivial

theorem union_l {a b : PanicSet} {q : Panic} (h : Admits a q) : Admits (a.union b) q :=
  h.mono (fun _ hg => mem_union_list.mpr (.inl hg)) (fun _ hn => mem_union_list.mpr (.inl hn))
    (fun ho => by simp [PanicSet.union, ho])

theorem union_r {a b : PanicSet} {q : Panic} (h : Admits b q) : Admits (a.union b) q :=
  h.mono (fun _ hg => mem_union_list.mpr (.inr hg)) (fun _ hn => mem_union_list.mpr (.inr hn))
    (fun ho => by simp [PanicSet.union, ho])

theorem union_cases {a b : PanicSet} {q : Panic} (h : Admits (a.union b) q) : Admits a q ∨ Admits b q := by
  unfold Admits at h ⊢
  generalize q.head = r at h ⊢
  cases r with
  | runtime g =>
      simp only [AdmitsH] at h ⊢
      rcases h with h | h | h | h
      · exact .inl (.inl h)
      · exact .inl (.inr (.inl h))
      · rcases mem_union_list.mp h with h | h
        · exact .inl (.inr (.inr (.inl h)))
        · exact .inr (.inr (.inr (.inl h)))
      · simp only [PanicSet.union, Bool.or_eq_true] at h
        rcases h with h | h
        · exact .inl (.inr (.inr (.inr h)))
        · exact .inr (.inr (.inr (.inr h)))
  | user v =>
      simp only [AdmitsH] at h ⊢
      rcases h with h | ⟨n, fs, rfl, hm⟩
      · simp only [PanicSet.union, Bool.or_eq_true] at h
        rcases h with h | h
        · exact .inl (.inl h)
        · exact .inr (.inl h)
      · rcases mem_union_list.mp hm with h | h
        · exact .inl (.inr ⟨n, fs, rfl, h⟩)
        · exact .inr (.inr ⟨n, fs, rfl, h⟩)
  | located | suppressing => exact .inl trivial

theorem le {a b : PanicSet} {q : Panic} (hle : a.le b = true) (h : Admits a q) : Admits b q := by
  unfold PanicSet.le at hle
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, Bool.or_eq_true,
    Bool.not_eq_true'] at hle
  obtain ⟨⟨⟨hg, hn⟩, ho⟩, _⟩ := hle
  refine h.mono hg hn fun h' => ?_
  rcases ho with ho | ho
  · rw [h'] at ho; cases ho
  · exact ho

/-- A panic of effects that fit a function type is one the type admits (R-11-FNTYPE-2). -/
theorem fits {a : PanicSet} {i : Bool} {c : FnPanics} {q : Panic} (hf : a.fitsFx i c = true)
    (h : Admits a q) : Admits (FnPanics.toSet i c) q := by
  unfold PanicSet.fitsFx at hf
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true,
    List.contains_iff_mem] at hf
  obtain ⟨_, hc⟩ := hf
  unfold Admits at h ⊢
  generalize q.head = r at h ⊢
  cases r with
  | runtime g =>
      simp only [AdmitsH, FnPanics.toSet] at h ⊢
      rcases h with h | h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · rcases hc with hc | ⟨⟨_, hg⟩, _⟩
        · exact .inr (.inr (.inr hc))
        · rcases hg _ h with h | h
          · exact .inr (.inl h)
          · exact .inr (.inr (.inl h))
      · rcases hc with hc | ⟨⟨ho, _⟩, _⟩
        · exact .inr (.inr (.inr hc))
        · rw [h] at ho; cases ho
  | user v =>
      simp only [AdmitsH, FnPanics.toSet] at h ⊢
      rcases hc with hc | ⟨⟨ho, _⟩, hn⟩
      · exact .inl hc
      · rcases h with h | ⟨n, fs, rfl, hm⟩
        · rw [h] at ho; cases ho
        · exact .inr ⟨n, fs, rfl, hn n hm⟩
  | located | suppressing => trivial

/-- What escapes a `try`: a panic the body admits that no handler catches is one the rest admits. -/
theorem minus {a : PanicSet} {q : Panic} {hs : List (Catch × String × List Stmt)} (h : Admits a q)
    (hn : findHandler q hs = none) : Admits (a.minus hs) q := by
  have hnc : ∀ c x b, (c, x, b) ∈ hs → catches c q.head = false := by
    intro c x b hm
    rw [catches_head]
    induction hs with
    | nil => cases hm
    | cons hd tl ih =>
        obtain ⟨c', x', b'⟩ := hd
        simp only [findHandler] at hn
        split at hn
        · cases hn
        · rename_i hc'
          rcases List.mem_cons.mp hm with he | hm
          · cases he; simpa using hc'
          · exact ih hn hm
  unfold Admits at h ⊢
  generalize q.head = r at h hnc ⊢
  unfold PanicSet.minus
  split
  · rename_i hany
    obtain ⟨⟨c, x, b⟩, hm, hc⟩ := List.any_eq_true.mp hany
    have h0 := hnc _ _ _ hm
    cases hf : c.filter with
    | others =>
        cases r with
        | runtime g =>
            simp only [catches, hf, catchesFilter, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h0
            simp only [AdmitsH]
            exact .inl (by simpa [Panic.cls] using h0.1)
        | user v => simp [catches, hf, catchesFilter, Panic.cls] at h0
        | located | suppressing => trivial
    | _ => simp [hf] at hc
  · cases r with
    | runtime g =>
        simp only [AdmitsH] at h ⊢
        rcases h with h | h | h | h
        · exact .inl h
        · exact .inr (.inl h)
        · by_cases hres : g.cls = .resource
          · refine .inr (.inr (.inl (List.mem_filter.mpr ⟨h, ?_⟩)))
            simp only [Bool.not_eq_true', List.any_eq_false]
            intro ⟨c, x, b⟩ hm
            cases hf : c.filter with
            | group g' =>
                have h0 := hnc _ _ _ hm
                simp only [catches, hf, catchesFilter, Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h0
                simp only [beq_iff_eq, Bool.not_eq_true, decide_eq_false_iff_not]
                rintro rfl
                rcases h0 with h0 | h0
                · exact h0 rfl
                · exact h0 hres
            | _ => simp [hf]
          · exact .inl hres
        · exact .inr (.inr (.inr h))
    | user v =>
        simp only [AdmitsH] at h ⊢
        rcases h with h | ⟨n, fs, rfl, hm⟩
        · exact .inl h
        · refine .inr ⟨n, fs, rfl, List.mem_filter.mpr ⟨hm, ?_⟩⟩
          simp only [Bool.not_eq_true', List.any_eq_false]
          intro ⟨c, x, b⟩ hmh
          cases hf : c.filter with
          | payload n' | typedPayload n' _ =>
              have h0 := hnc _ _ _ hmh
              simp only [catches, hf, catchesFilter, beq_eq_false_iff_ne, ne_eq] at h0
              simp only [beq_iff_eq, Bool.not_eq_true, decide_eq_false_iff_not]
              rintro rfl; exact h0 rfl
          | _ => simp [hf]
    | located | suppressing => trivial

end Admits

/-! ## Inclusion of effects -/

/-- `a` is within `b`: every panic `a` admits `b` admits, and `a` is pure where `b` is. -/
structure Sub (a b : PanicSet) : Prop where
  adm : ∀ q, Admits a q → Admits b q
  pure : b.impure = false → a.impure = false

namespace Sub

theorem refl (a : PanicSet) : Sub a a := ⟨fun _ h => h, id⟩

theorem trans {a b c : PanicSet} (h1 : Sub a b) (h2 : Sub b c) : Sub a c :=
  ⟨fun q h => h2.adm q (h1.adm q h), fun h => h1.pure (h2.pure h)⟩

theorem ul {a b : PanicSet} : Sub a (a.union b) :=
  ⟨fun _ => Admits.union_l, fun h => by simp only [PanicSet.union, Bool.or_eq_false_iff] at h; exact h.1⟩

theorem ur {a b : PanicSet} : Sub b (a.union b) :=
  ⟨fun _ => Admits.union_r, fun h => by simp only [PanicSet.union, Bool.or_eq_false_iff] at h; exact h.2⟩

theorem union {a b c : PanicSet} (h1 : Sub a c) (h2 : Sub b c) : Sub (a.union b) c :=
  ⟨fun q h => (Admits.union_cases h).elim (h1.adm q) (h2.adm q),
    fun h => by simp only [PanicSet.union, Bool.or_eq_false_iff]; exact ⟨h1.pure h, h2.pure h⟩⟩

theorem empty {a : PanicSet} : Sub {} a :=
  ⟨fun _ h => h.mono (fun _ h => by cases h) (fun _ h => by cases h) (fun h => by cases h), fun _ => rfl⟩

theorem ofLe {a b : PanicSet} (h : a.le b = true) : Sub a b := by
  refine ⟨fun _ => Admits.le h, fun hb => ?_⟩
  unfold PanicSet.le at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  rcases h.2 with h | h
  · exact h
  · rw [hb] at h; cases h

/-- Effects that fit a function type are within the set it declares (R-11-FNTYPE-2). -/
theorem ofFits {a : PanicSet} {i : Bool} {c : FnPanics} (h : a.fitsFx i c = true) :
    Sub a (FnPanics.toSet i c) := by
  refine ⟨fun _ => Admits.fits h, fun hi => ?_⟩
  unfold PanicSet.fitsFx at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  rcases h.1 with h | h
  · exact h
  · simp only [FnPanics.toSet] at hi; rw [hi] at h; cases h

theorem l {a b c : PanicSet} (h : Sub a b) : Sub a (b.union c) := h.trans ul
theorem r {a b c : PanicSet} (h : Sub a c) : Sub a (b.union c) := h.trans ur

end Sub

theorem minus_impure (a : PanicSet) (hs : List (Catch × String × List Stmt)) :
    (a.minus hs).impure = a.impure := by
  unfold PanicSet.minus; split <;> rfl

/-! ## Effects of a computation -/

abbrev GwLog := List (String × List Val × Nat)

/-- When `P` is pure, the gateway log is still `L`. -/
abbrev Lg (P : PanicSet) (L : GwLog) (s : St) : Prop := P.impure = false → s.gwLog = L

/-- An abrupt completion within `P`: the log as `Lg`, and its panic one `P` admits. -/
abbrev FE (P : PanicSet) (L : GwLog) (e : Signal) (s : St) : Prop :=
  Lg P L s ∧ ∀ q, e = .panic q → Admits P q

/-- **`x` has the effects `P`**: every panic it ends in is one `P` admits, and when `P` is pure it
takes no oracle step (the gateway log is unchanged). -/
def FxH (P : PanicSet) (x : M α) : Prop := ∀ L, Hoare (Lg P L) x (fun _ => Lg P L) (FE P L)

/-- A computation with no effects: it raises only logic, fatal and ambient groups and takes no
oracle step. -/
abbrev Quiet (x : M α) : Prop := FxH {} x

namespace FxH

variable {P : PanicSet}

theorem pure' (a : α) : FxH P (pure a : M α) := fun _ => Hoare.pure' fun _ h => h

theorem bind' {x : M α} {f : α → M β} (hx : FxH P x) (hf : ∀ a, FxH P (f a)) : FxH P (x >>= f) :=
  fun L => Hoare.bind' (hx L) fun a => hf a L

theorem throw' {e : Signal} (he : ∀ q, e = .panic q → Admits P q) : FxH P (throw e : M α) :=
  fun _ => Hoare.throw' fun _ h => ⟨h, he⟩

theorem stuck' (m : String) : FxH P (stuck m : M α) := throw' fun _ h => by cases h

theorem raise' {g : Catalogue} (hg : g.cls ≠ .resource ∨ g.ambient = true) : FxH P (raise g : M α) :=
  throw' fun _ h => by cases h; exact Admits.of_runtime hg

theorem fuel' : FxH P (throw .fuel : M α) := throw' fun _ h => by cases h

theorem stuckThen {f : α → M β} (m : String) : FxH P (stuck m >>= f) :=
  fun L => Hoare.bind' (R := fun _ _ => False) (stuck' (α := α) m L) fun _ _ h => h.elim

theorem raiseThen {g : Catalogue} {f : α → M β} (hg : g.cls ≠ .resource ∨ g.ambient = true) :
    FxH P (raise g >>= f) :=
  fun L => Hoare.bind' (R := fun _ _ => False) (raise' (α := α) hg L) fun _ _ h => h.elim

theorem mono {a b : PanicSet} {x : M α} (h : Sub a b) (hx : FxH a x) : FxH b x := by
  intro L
  cases hb : b.impure
  · have ha := h.pure hb
    exact Hoare.conseq (hx L) (fun s hs _ => hs hb) (fun _ s hs _ => hs ha)
      (fun e s ⟨hs, hq⟩ => ⟨fun _ => hs ha, fun q hq' => h.adm q (hq q hq')⟩)
  · refine Hoare.intro fun s0 _ => ?_
    exact Hoare.conseq (hx s0.gwLog) (fun s hs _ => by rw [hs]) (fun _ _ _ hf => by rw [hb] at hf; cases hf)
      (fun e s ⟨_, hq⟩ => ⟨fun hf => (by rw [hb] at hf; cases hf), fun q hq' => h.adm q (hq q hq')⟩)

theorem fx {x : M α} (h : Quiet x) : FxH P x := mono Sub.empty h

theorem get' : FxH P (get : M St) := fun _ => Hoare.post Hoare.get' fun _ _ ⟨h, _⟩ => h

theorem modifyKeep {g : St → St} (hg : ∀ s, (g s).gwLog = s.gwLog) : FxH P (modify g : M PUnit) :=
  fun _ => Hoare.post Hoare.modify' fun _ _ ⟨s0, h0, he⟩ hp => by subst he; rw [hg]; exact h0 hp

theorem forIn' {l : List α} {f : α → PUnit → M (ForInStep PUnit)} (hf : ∀ a ∈ l, FxH P (f a ⟨⟩)) :
    FxH P (forIn l ⟨⟩ f) := fun L => Hoare.forIn' fun a ha => hf a ha L

theorem mapM' {l : List α} {f : α → M β} (hf : ∀ a ∈ l, FxH P (f a)) : FxH P (l.mapM f) :=
  fun L => Hoare.post (Hoare.mapM' (R := fun _ => True) fun a ha => Hoare.post (hf a ha L)
    fun _ _ h => ⟨h, trivial⟩) fun _ _ h => h.1

/-- `attempt` keeps the completion's admission as a fact about its value. -/
theorem attempt_h {x : M α} (hx : FxH P x) (L : GwLog) {E : Signal → St → Prop} :
    Hoare (Lg P L) (attempt x) (fun r s => Lg P L s ∧ ∀ q, r = .error (.panic q) → Admits P q) E :=
  Hoare.attempt' (Hoare.conseq (hx L) (fun _ h => h) (fun _ _ h => ⟨h, fun _ h' => by cases h'⟩)
    (fun e _ ⟨h, hq⟩ => ⟨h, fun q h' => hq q (by cases h'; rfl)⟩))

/-- Run `x` with effects `B`, then `f` of its completion: `f` may catch what `x` raises, so `B` need
not be within `P`, only pure where `P` is. -/
theorem attemptBind {B : PanicSet} {x : M α} {f : Except Signal α → M β}
    (hp : P.impure = false → B.impure = false) (hx : FxH B x)
    (hf : ∀ r, (∀ q, r = .error (.panic q) → Admits B q) → FxH P (f r)) : FxH P (attempt x >>= f) := by
  intro L
  cases hP : P.impure
  · have hB := hp hP
    refine Hoare.bind' (Hoare.conseq (attempt_h hx L) (fun s hs _ => hs hP)
      (fun r s ⟨h, hi⟩ => ⟨fun _ => h hB, hi⟩) (fun _ _ h => h)) fun r => Hoare.assume fun hr => hf r hr L
  · refine Hoare.intro fun s0 _ => ?_
    refine Hoare.bind' (Hoare.conseq (attempt_h hx s0.gwLog) (fun s hs _ => by rw [hs])
      (fun r s ⟨_, hi⟩ => ⟨fun h => (by rw [hP] at h; cases h), hi⟩) (fun _ _ h => h)) fun r =>
        Hoare.assume fun hr => hf r hr L

theorem liftExcept' {r : Except Signal α} (h : ∀ q, r = .error (.panic q) → Admits P q) :
    FxH P (liftExcept r) := by
  cases r with
  | ok a => exact pure' a
  | error e => exact throw' fun q hq => h q (by rw [hq])

theorem withScope' {x : M α} (hx : FxH P x) : FxH P (withScope x) := by
  unfold withScope
  refine bind' get' fun st => ?_
  refine attemptBind id hx fun r hr => ?_
  exact bind' (modifyKeep fun _ => rfl) fun _ => liftExcept' hr

theorem frameCall' {x : M α} (hx : FxH P x) : FxH P (frameCall x) := by
  intro L
  refine Hoare.frameCall' (fun s hs _ => ?_) (fun s hs _ => ⟨hs, fun q hq => by
    cases hq; exact Admits.ambient (by decide)⟩)
  exact Hoare.conseq (hx L) (fun t ht hp => by rw [ht]; exact hs hp) (fun _ t h hp => h hp)
    (fun e t ⟨h, hq⟩ => ⟨fun hp => h hp, hq⟩)

/-- An impure `P` constrains panics only. -/
theorem ofTT {x : M α} (hP : P.impure = true)
    (h : Hoare (fun _ => True) x (fun _ _ => True) (fun e _ => ∀ q, e = .panic q → Admits P q)) : FxH P x :=
  fun _ => Hoare.conseq h (fun _ _ => trivial) (fun _ _ _ hf => by rw [hP] at hf; cases hf)
    (fun e _ h => ⟨fun hf => (by rw [hP] at hf; cases hf), h⟩)

theorem tt {x : M α} (h : FxH P x) :
    Hoare (fun _ => True) x (fun _ _ => True) (fun e _ => ∀ q, e = .panic q → Admits P q) :=
  Hoare.intro fun s0 _ => Hoare.conseq (h s0.gwLog) (fun s hs _ => by rw [hs]) (fun _ _ _ => trivial)
    (fun _ _ h => h.2)

/-- Add a fact about the value of `x`, proved separately. -/
theorem withPost {x : M α} {R : α → Prop} (hx : FxH P x)
    (hr : Hoare (fun _ => True) x (fun a _ => R a) (fun _ _ => True)) (L : GwLog) :
    Hoare (Lg P L) x (fun a s => Lg P L s ∧ R a) (FE P L) := by
  intro s hs
  have h1 := hx L s hs
  have h2 := hr s trivial
  revert h1 h2
  generalize (ExceptT.run x).run s = p
  obtain ⟨r, s'⟩ := p
  cases r
  · exact fun h1 _ => h1
  · exact fun h1 h2 => ⟨h1, h2⟩

end FxH

/-! ## Computations with no effects -/

theorem lookup_q {x : String} : Quiet (lookup x) := by
  unfold lookup
  refine FxH.bind' FxH.get' fun st => ?_
  split
  · exact FxH.pure' _
  · exact FxH.stuck' _

theorem readVar_q {x : String} : Quiet (readVar x) := by
  unfold readVar
  refine FxH.bind' lookup_q fun b => ?_
  split
  · exact FxH.pure' _
  · exact FxH.stuck' _

theorem setVal_q {x : String} {o : Option Val} : Quiet (setVal x o) := by
  unfold setVal; exact FxH.modifyKeep fun _ => rfl

theorem declare_q {x : String} {ty : Option Ty} {v : Val} : Quiet (declare x ty v) := by
  unfold declare
  refine FxH.bind' FxH.get' fun st => ?_
  dsimp only
  split
  · exact FxH.stuckThen _
  · exact FxH.modifyKeep fun _ => rfl

theorem findFn_q {cx : Ctx} {f : String} : Quiet (findFn cx f) := by
  unfold findFn
  split
  · exact FxH.pure' _
  · exact FxH.stuck' _

/-- `findFn`, with the function it finds. -/
theorem findFn_fx {cx : Ctx} {f : String} {P : PanicSet} (L : GwLog) :
    Hoare (Lg P L) (findFn cx f) (fun fn s => Lg P L s ∧ cx.prog.fns.find? (·.name == f) = some fn) (FE P L) := by
  refine FxH.withPost (FxH.fx findFn_q) ?_ L
  unfold findFn
  split
  · rename_i fn h; exact Hoare.pure' fun _ _ => h
  · exact Hoare.stuck' fun _ _ => trivial

/-- The effect check of a call through a value, with what it establishes. -/
theorem checkFx_fx {cx : Ctx} {f : String} {i : Bool} {c : FnPanics} {P : PanicSet} (L : GwLog) :
    Hoare (Lg P L) (checkFx cx f i c) (fun _ s => Lg P L s ∧ (cx.prog.fxTable.get f).fitsFx i c = true)
      (FE P L) := by
  unfold checkFx
  split
  · exact Hoare.pure' fun _ h => ⟨h, ‹_›⟩
  · exact Hoare.stuck' fun _ h => ⟨h, fun _ hq => by cases hq⟩

theorem checkLive_q {v : Val} : Quiet (checkLive v) := by
  unfold checkLive
  split
  · refine FxH.bind' FxH.get' fun st => ?_
    split
    · exact FxH.pure' _
    · exact FxH.stuck' _
  · exact FxH.pure' _

theorem conform_q {t : Ty} {v : Val} : Quiet (conform t v) := fun L =>
  Hoare.intro fun s0 h0 => Hoare.conseq (conform_sig t v s0) (fun _ h => h)
    (fun _ s h => by subst h; exact h0) (fun e s ⟨h, hc⟩ => ⟨by subst h; exact h0, fun q hq => by
      subst hq
      rcases hc with hc | ⟨m, hc⟩
      · cases hc; exact Admits.of_runtime (.inl (by decide))
      · cases hc⟩)

theorem checkPos_q {t : Ty} {v : Val} : Quiet (checkPos t v) := fun L =>
  Hoare.intro fun s0 h0 => Hoare.conseq (checkPos_sig t v s0) (fun _ h => h)
    (fun _ s h => by subst h; exact h0) (fun e s ⟨h, m, hc⟩ => ⟨by subst h; exact h0, fun q hq => by
      subst hq; cases hc⟩)

theorem evalPrim_rt {op : Prim} {vs : List Val} {s s' : St} {e : Signal}
    (h : (ExceptT.run (evalPrim op vs)).run s = (.error e, s')) : ∀ q, e = .panic q → RtPanic q := by
  unfold evalPrim at h
  split at h
  all_goals (try simp only [run_pure, run_throw, stuck, raise, orderResult, grown] at h)
  all_goals (try (split at h <;> (try simp only [run_pure, run_throw, stuck, raise, grown] at h)))
  all_goals (try (split at h <;> (try simp only [run_pure, run_throw, stuck, raise] at h)))
  all_goals (try (have hf := congrArg Prod.fst h; simp at hf; done))
  all_goals (cases h; intro q hq; cases hq)
  all_goals exact ⟨_, rfl, by decide⟩

theorem Quiet.ofSt {x : M α} (hst : StPres x)
    (hr : ∀ s s' e, (ExceptT.run x).run s = (.error e, s') → ∀ q, e = .panic q → RtPanic q) : Quiet x := by
  intro L s hs
  have he := hst s
  have hr' := hr s
  revert he hr'
  generalize (ExceptT.run x).run s = p
  obtain ⟨r, s'⟩ := p
  intro he hr'
  cases he
  cases r with
  | ok a => exact hs
  | error e => exact ⟨hs, fun q hq => Admits.of_rt (hr' _ _ rfl q hq)⟩

theorem evalPrim_q {op : Prim} {vs : List Val} : Quiet (evalPrim op vs) :=
  Quiet.ofSt (evalPrim_st op vs) fun _ _ _ h => evalPrim_rt h

theorem checkModes_q {fn : Fn} {args : List Arg} : Quiet (checkModes fn args) := by
  unfold checkModes
  dsimp only
  have rest : Quiet (do
      forIn (fn.params.zip args) PUnit.unit fun pa _ => do
        match pa.2 with
        | .loan _ => unless pa.1.isMutable do stuck s!"loan to ordinary parameter {pa.1.name}"
        | .value _ => if pa.1.isMutable then stuck s!"value to mutable parameter {pa.1.name}"
        pure (ForInStep.yield PUnit.unit)
      let loans := args.filterMap fun | .loan x => some x | _ => none
      if loans.eraseDups.length != loans.length then stuck "variable loaned twice in one call") := by
    refine FxH.bind' (FxH.forIn' fun pa _ => ?_) fun _ => ?_
    · dsimp only
      split <;> split <;> first
        | exact FxH.pure' _
        | exact FxH.stuckThen _
    · dsimp only
      split
      · exact FxH.stuck' _
      · exact FxH.pure' _
  split
  · exact FxH.stuckThen _
  · exact rest

theorem moveOne_q {x : String} : Quiet (moveOne x) := by
  unfold moveOne
  refine FxH.bind' lookup_q fun b => ?_
  split
  · exact setVal_q
  · exact FxH.pure' _

theorem moveAll_q : ∀ {xs : List String}, Quiet (moveAll xs)
  | [] => by rw [moveAll]; exact FxH.pure' _
  | _ :: _ => by rw [moveAll]; exact FxH.bind' moveOne_q fun _ => moveAll_q

theorem bindParams_q {fn : Fn} {vs : List Val} : Quiet (bindParams fn vs) := by
  unfold bindParams
  refine FxH.bind' (FxH.forIn' fun pv _ => ?_) fun _ => FxH.pure' _
  dsimp only
  refine FxH.bind' conform_q fun v' => ?_
  refine FxH.bind' checkPos_q fun _ => ?_
  refine FxH.bind' declare_q fun _ => ?_
  refine FxH.bind' declare_q fun _ => ?_
  exact FxH.pure' _

/-! ## Oracle steps -/

/-- The trust premise for release steps (§7, R-15-WITH-13): a release panics only with an ambient
group. `OracleSound` (the premise of T1 and T2) implies it. -/
def ReleaseTrusted (cx : Ctx) : Prop := ∀ vs k g, cx.oracle releaseGw vs k = .raise g → ReleaseRaise g

theorem ReleaseRaise.ambient {g : Catalogue} (h : ReleaseRaise g) : g.ambient = true := by
  rcases h with rfl | rfl <;> rfl

theorem OracleSound.releaseTrusted {cx : Ctx} (h : OracleSound cx) : ReleaseTrusted cx := by
  intro vs k g hg
  have := h releaseGw vs k
  rw [hg] at this
  exact this.1

/-- A gateway step raises only what `conform` does (a logic group); it is an oracle step. -/
theorem gatewayStep_fx {cx : Ctx} {g : String} {vs : List Val} {P : PanicSet} :
    Hoare (fun _ => True) (gatewayStep cx g vs) (fun _ _ => True) (fun e _ => ∀ q, e = .panic q → Admits P q) := by
  unfold gatewayStep
  split
  · rename_i gw _
    split
    · exact Hoare.bind' (R := fun _ _ => False) (Hoare.stuck' fun _ _ _ h => by cases h) fun _ _ h => h.elim
    refine Hoare.bind' (Hoare.forIn' (I := fun _ => True) fun v _ =>
      Hoare.bind' (FxH.tt (P := P) (FxH.fx checkLive_q)) fun _ => Hoare.pure' fun _ _ => trivial) fun _ => ?_
    refine Hoare.bind' Hoare.get' fun st => ?_
    refine Hoare.bind' (R := fun _ _ => True) (Hoare.post Hoare.set' fun _ _ _ => trivial) fun _ => ?_
    split
    · exact Hoare.throw' fun _ _ _ h => by cases h
    · unfold newHandle
      refine Hoare.bind' Hoare.get' fun st' => ?_
      refine Hoare.bind' (R := fun _ _ => True) (Hoare.post Hoare.set' fun _ _ _ => trivial) fun _ => ?_
      exact Hoare.pure' fun _ _ => trivial
    · exact FxH.tt (FxH.fx conform_q)
    · exact Hoare.stuck' fun _ _ _ h => by cases h
  · exact Hoare.stuck' fun _ _ _ h => by cases h

theorem noPanic_adm {x : M α} {Q : α → St → Prop} {P : PanicSet}
    (h : Hoare (fun _ => True) x Q (fun e _ => ∀ q, e = .panic q → False)) :
    Hoare (fun _ => True) x Q (fun e _ => ∀ q, e = .panic q → Admits P q) :=
  Hoare.conseq h (fun _ h => h) (fun _ _ h => h) (fun _ _ h q hq => (h q hq).elim)

/-- What a release step answers: no panic, or an ambient one. -/
def RQ (q : Option Panic) : Prop := ∀ p, q = some p → RtPanic p.head

theorem releaseId_fx {cx : Ctx} (ho : ReleaseTrusted cx) {i : HandleId} :
    Hoare (fun _ => True) (releaseId cx i) (fun q _ => RQ q) (fun e _ => ∀ q, e = .panic q → False) :=
  Hoare.releaseId' (fun s _ _ q hq => by
      rcases hq with rfl | ⟨g, hg, rfl⟩
      · intro p hp; cases hp
      · intro p hp; cases hp; exact ⟨g, rfl, .inr (ReleaseRaise.ambient (ho _ _ _ hg))⟩)
    (fun _ _ _ q hq => by cases hq) (fun _ _ _ _ q hq => by cases hq)

/-- A release step's effects within `R`: the panic it answers and every panic it ends in are ones
`R` admits (`R` is impure: a release is an oracle step or a call that may take one). -/
def RelFx (R : PanicSet) (x : M (Option Panic)) : Prop :=
  Hoare (fun _ => True) x (fun q _ => ∀ p, q = some p → Admits R p)
    (fun e _ => ∀ q, e = .panic q → Admits R q)

theorem releaseId_relFx {cx : Ctx} (ho : ReleaseTrusted cx) {i : HandleId} {R : PanicSet} :
    RelFx R (releaseId cx i) :=
  Hoare.conseq (releaseId_fx ho) (fun _ h => h) (fun _ _ h p hp => Admits.of_head (h p hp))
    (fun _ _ h q hq => (h q hq).elim)

/-- Releasing during an unwind (R-15-WITH-14): the panic in flight stays the head. -/
theorem releaseUnwind_fxG {step : α → M (Option Panic)} {R : PanicSet} : ∀ (p : Panic) (us : List α),
    (∀ u ∈ us, RelFx R (step u)) →
    Hoare (fun _ => True) (releaseUnwind step p us) (fun p' _ => p'.head = p.head)
      (fun e _ => ∀ q, e = .panic q → Admits R q)
  | p, [], _ => by rw [releaseUnwind]; exact Hoare.pure' fun _ _ => rfl
  | p, u :: us, hs => by
      rw [releaseUnwind]
      have hs' : ∀ v ∈ us, RelFx R (step v) := fun v hv => hs v (List.mem_cons_of_mem _ hv)
      refine Hoare.bind' (hs u (List.mem_cons.mpr (.inl rfl))) fun q => ?_
      cases q with
      | none => exact Hoare.pre (releaseUnwind_fxG p us hs') fun _ _ => trivial
      | some q =>
          exact Hoare.pre (Hoare.post (releaseUnwind_fxG _ us hs') fun _ _ h => h.trans (Panic.head_suppress _ _))
            fun _ _ => trivial

/-- Releasing with no panic in flight (R-15-WITH-13): the first release panic, carrying the ones
the remaining releases raised. -/
theorem releaseAll_fxG {step : α → M (Option Panic)} {R : PanicSet} : ∀ (us : List α),
    (∀ u ∈ us, RelFx R (step u)) → RelFx R (releaseAll step us)
  | [], _ => by rw [releaseAll]; exact Hoare.pure' fun _ _ p hp => by cases hp
  | u :: us, hs => by
      rw [releaseAll]
      have hs' : ∀ v ∈ us, RelFx R (step v) := fun v hv => hs v (List.mem_cons_of_mem _ hv)
      refine Hoare.bind' (hs u (List.mem_cons.mpr (.inl rfl))) fun q => ?_
      cases q with
      | none => exact Hoare.pre (releaseAll_fxG us hs') fun _ _ => trivial
      | some q =>
          refine Hoare.intro fun s0 h0 => Hoare.map' (Hoare.conseq (releaseUnwind_fxG q us hs')
            (fun _ _ => trivial) (fun p' _ h p hp => ?_) (fun _ _ h => h))
          cases hp; exact Admits.head_eq h (h0 q rfl)

/-- Leaving a `with` (R-15-WITH-13, R-15-WITH-14): the panic it ends in is the body's, carrying the
release panics it suppressed, or a release panic. -/
theorem withExit_fxG {step : α → M (Option Panic)} {units : Val → List α} {R P : PanicSet}
    (hs : ∀ v, ∀ u ∈ units v, RelFx R (step u)) (hRP : Sub R P) {h : String} {r : Except Signal Unit}
    (hr : ∀ q, r = .error (.panic q) → Admits P q) :
    Hoare (fun _ => True) (withExit step units h r) (fun _ _ => True) (fun e _ => ∀ q, e = .panic q → Admits P q) := by
  have hopt : ∀ o : Option Val, ∀ u ∈ (o.map units).getD [], RelFx R (step u) := by
    intro o; cases o with
    | none => intro u hu; cases hu
    | some v => exact hs v
  have hE : ∀ {β : Type} {x : M β} {Q : β → St → Prop},
      Hoare (fun _ => True) x Q (fun e _ => ∀ q, e = .panic q → Admits R q) →
      Hoare (fun _ => True) x Q (fun e _ => ∀ q, e = .panic q → Admits P q) := fun h =>
    Hoare.conseq h (fun _ h => h) (fun _ _ h => h) (fun _ _ h q hq => hRP.adm q (h q hq))
  rcases withExit_cases step units h r with ⟨habort, he⟩ | ⟨p, rfl, he⟩ | ⟨hnorm, he⟩ <;> rw [he]
  · rcases habort with rfl | ⟨m, rfl⟩ | rfl <;> exact Hoare.throw' fun _ _ q hq => by cases hq
  · unfold withUnwind
    refine Hoare.bind' (FxH.tt (P := P) (FxH.fx lookup_q)) fun b => ?_
    refine Hoare.bind' (hE (releaseUnwind_fxG _ _ (hopt b.val))) fun p' => ?_
    exact Hoare.intro fun s0 h0 => Hoare.throw' fun _ _ q hq => by
      cases hq; exact Admits.head_eq h0 (hr p rfl)
  · unfold withNormal
    refine Hoare.bind' (FxH.tt (P := P) (FxH.fx lookup_q)) fun b => ?_
    refine Hoare.bind' (hE (releaseAll_fxG _ (hopt b.val))) fun q => ?_
    refine Hoare.intro fun s0 h0 => ?_
    cases q with
    | none =>
        dsimp only
        rcases hnorm with rfl | ⟨v, rfl⟩ | rfl | rfl
        · exact Hoare.pure' fun _ _ => trivial
        all_goals exact Hoare.throw' fun _ _ q hq => by cases hq
    | some q =>
        dsimp only
        split
        · refine Hoare.bind' (Hoare.pre (hE (releaseUnwind_fxG _ _ (hs _))) fun _ _ => trivial) fun p' =>
            Hoare.intro fun s1 h1 => Hoare.throw' fun _ _ q' hq => by
              cases hq; exact hRP.adm _ (Admits.head_eq h1 (h0 q rfl))
        · exact Hoare.throw' fun _ _ q' hq => by cases hq; exact hRP.adm _ (h0 q rfl)

/-- The panic postcondition of a computation whose panics `P` admits. -/
def PE (P : PanicSet) (e : Signal) (_ : St) : Prop := ∀ q, e = .panic q → Admits P q

/-- The merge loop raises only what its resolver and its release steps raise. -/
theorem mergeAll_tt {P : PanicSet} {a b : String} {resolve : Val → Val → Val → M Val}
    {step : RelUnit → M (Option Panic)} {units : Val → List RelUnit}
    (hr : ∀ k va vb, Hoare (fun _ => True) (resolve k va vb) (fun _ _ => True) (PE P))
    (hs : ∀ v, ∀ u ∈ units v, RelFx P (step u)) :
    ∀ es, Hoare (fun _ => True) (mergeAll a b resolve step units es) (fun _ _ => True) (PE P)
  | [] => by rw [mergeAll]; exact Hoare.pure' fun _ _ => trivial
  | (k, vb) :: es => by
      rw [mergeAll]
      refine Hoare.bind' ?_ fun _ => mergeAll_tt hr hs es
      unfold mergeOne
      refine Hoare.bind' (FxH.tt (FxH.fx lookup_q)) fun _ => ?_
      split
      · split
        · refine Hoare.bind' (FxH.tt (FxH.fx evalPrim_q)) fun _ => ?_
          exact Hoare.bind' (FxH.tt (FxH.fx setVal_q)) fun _ => FxH.tt (FxH.fx setVal_q)
        · rename_i va _ _
          refine Hoare.bind' (hr _ _ _) fun _ => ?_
          refine Hoare.bind' (FxH.tt (FxH.fx setVal_q)) fun _ => ?_
          refine Hoare.bind' (FxH.tt (FxH.fx setVal_q)) fun _ => ?_
          refine Hoare.bind' (releaseAll_fxG _ fun u hu => ?_) fun q => Hoare.intro fun s0 h0 => ?_
          · rcases List.mem_append.mp hu with h | h
            · exact hs va u h
            · exact hs vb u h
          cases q with
          | none => exact Hoare.pure' fun _ _ => trivial
          | some p => exact Hoare.throw' fun _ _ q hq => by cases hq; exact h0 p rfl
      · exact Hoare.stuck' fun _ _ _ h => by cases h

/-- `findFn`, with the function it found. -/
theorem findFn_tt {cx : Ctx} {f : String} {P : PanicSet} :
    Hoare (fun _ => True) (findFn cx f) (fun fn _ => cx.prog.fns.find? (·.name == f) = some fn) (PE P) := by
  unfold findFn
  split
  · rename_i fn hf; exact Hoare.pure' fun _ _ => hf
  · exact Hoare.stuck' fun _ _ _ h => by cases h

/-! ## The analysis, piece by piece -/

section sets
variable {S : Summaries}

theorem sub_args_mem : ∀ {es : List Expr} {e : Expr}, e ∈ es → Sub (exprPanics S e) (argsPanics S es)
  | _ :: es, e, h => by
      rw [argsPanics]
      rcases List.mem_cons.mp h with rfl | h
      · exact Sub.ul
      · exact (sub_args_mem h).r

theorem sub_arms_mem : ∀ {arms : List (Pat × List Stmt)} {p : Pat} {b : List Stmt}, (p, b) ∈ arms →
    Sub (blockPanics S b) (armsPanics S arms)
  | (_, _) :: as, p, b, h => by
      rw [armsPanics]
      rcases List.mem_cons.mp h with h | h
      · cases h; exact Sub.ul
      · exact (sub_arms_mem h).r

theorem sub_handlers_mem : ∀ {hs : List (Catch × String × List Stmt)} {c : Catch} {x : String}
    {b : List Stmt}, (c, x, b) ∈ hs → Sub (blockPanics S b) (handlersPanics S hs)
  | (_, _, _) :: hs, c, x, b, h => by
      rw [handlersPanics]
      rcases List.mem_cons.mp h with h | h
      · cases h; exact Sub.ul
      · exact (sub_handlers_mem h).r

end sets

/-- A function's effects include those of its `require`, body and `ensure`. -/
theorem fnBase_sub (S : Summaries) (fn : Fn) : Sub (fnBasePanics S fn) (fnPanics S fn) := by
  unfold fnPanics
  split
  · exact Sub.ul
  · exact Sub.refl _

/-- The effect table is closed: a function found by name is within its entry. -/
theorem fn_sub {p : Program} (hcl : summariesClosed p = true) {f : String} {fn : Fn}
    (hf : p.fns.find? (·.name == f) = some fn) : Sub (fnPanics p.fxTable fn) (p.fxTable.get f) := by
  have hname : fn.name = f := by simpa using List.find?_some hf
  have hmem := List.mem_of_find?_eq_some hf
  unfold summariesClosed at hcl
  have := (Bool.and_eq_true _ _ ▸ List.all_eq_true.mp hcl fn hmem).1
  rw [hname] at this
  exact Sub.ofLe this

/-- A declared `release` function is within the release entry `releaseGw`. -/
theorem fn_rel_sub {p : Program} (hcl : summariesClosed p = true) {r : String} {fn : Fn}
    (hf : p.releaseFn r = some fn) : Sub (fnPanics p.fxTable fn) (p.fxTable.get releaseGw) := by
  unfold Program.releaseFn at hf
  have hr : fn.releases = some r := by simpa using List.find?_some hf
  have hmem := List.mem_of_find?_eq_some hf
  unfold summariesClosed at hcl
  have := (Bool.and_eq_true _ _ ▸ List.all_eq_true.mp hcl fn hmem).2
  rw [hr] at this
  exact Sub.ofLe (by simpa using this)

/-- A release unit whose call is within the release entry. -/
def UnitFx (S : Summaries) : RelUnit → Prop
  | .handle _ => True
  | .call fn _ => Sub (fnPanics S fn) (S.get releaseGw)

mutual
theorem relUnits_fx {p : Program} (hcl : summariesClosed p = true) : ∀ v : Val,
    ∀ u ∈ Val.relUnits p v, UnitFx p.fxTable u
  | .handle _ => by rw [Val.relUnits]; intro u hu; simp only [List.mem_singleton] at hu; subst hu; trivial
  | .record r fvs => by
      rw [Val.relUnits]
      split
      · rename_i fn hf
        intro u hu; simp only [List.mem_singleton] at hu; subst hu; exact fn_rel_sub hcl hf
      · exact relUnitsFields_fx hcl fvs
  | .tagged _ v => by rw [Val.relUnits]; exact relUnits_fx hcl v
  | .some v => by rw [Val.relUnits]; exact relUnits_fx hcl v
  | .closure _ v => by rw [Val.relUnits]; exact relUnits_fx hcl v
  | .iter v _ => by rw [Val.relUnits]; exact relUnits_fx hcl v
  | .list vs => by rw [Val.relUnits]; exact relUnitsList_fx hcl vs
  | .set vs => by rw [Val.relUnits]; exact relUnitsList_fx hcl vs
  | .map es => by rw [Val.relUnits]; exact relUnitsPairs_fx hcl es
  | .int _ | .dec .. | .flt .. | .bool _ | .lit .. | .none => by
      rw [Val.relUnits]; intro u hu; cases hu

theorem relUnitsFields_fx {p : Program} (hcl : summariesClosed p = true) : ∀ fs : List (String × Val),
    ∀ u ∈ Val.relUnitsFields p fs, UnitFx p.fxTable u
  | [] => by rw [Val.relUnitsFields]; intro u hu; cases hu
  | (_, v) :: fs => by
      rw [Val.relUnitsFields]; intro u hu
      rcases List.mem_append.mp hu with hu | hu
      · exact relUnits_fx hcl v u hu
      · exact relUnitsFields_fx hcl fs u hu

theorem relUnitsList_fx {p : Program} (hcl : summariesClosed p = true) : ∀ vs : List Val,
    ∀ u ∈ Val.relUnitsList p vs, UnitFx p.fxTable u
  | [] => by rw [Val.relUnitsList]; intro u hu; cases hu
  | v :: vs => by
      rw [Val.relUnitsList]; intro u hu
      rcases List.mem_append.mp hu with hu | hu
      · exact relUnits_fx hcl v u hu
      · exact relUnitsList_fx hcl vs u hu

theorem relUnitsPairs_fx {p : Program} (hcl : summariesClosed p = true) : ∀ es : List (Val × Val),
    ∀ u ∈ Val.relUnitsPairs p es, UnitFx p.fxTable u
  | [] => by rw [Val.relUnitsPairs]; intro u hu; cases hu
  | (k, v) :: es => by
      rw [Val.relUnitsPairs]; intro u hu
      rcases List.mem_append.mp hu with hu | hu
      · rcases List.mem_append.mp hu with hu | hu
        · exact relUnits_fx hcl k u hu
        · exact relUnits_fx hcl v u hu
      · exact relUnitsPairs_fx hcl es u hu
end

theorem bindRelease_q {fn : Fn} {vs : List Val} : Quiet (bindRelease fn vs) := by
  unfold bindRelease
  refine FxH.bind' (FxH.forIn' fun pv _ => ?_) fun _ => FxH.pure' _
  dsimp only
  exact FxH.bind' declare_q fun _ => FxH.pure' _

/-- The units of the consumed parameters still live are release units of values. -/
theorem lentUnitsOf_fx {p : Program} (hcl : summariesClosed p = true) (env : List (String × Binding)) :
    ∀ ps : List (Param × Val), ∀ u ∈ lentUnitsOf p env ps, UnitFx p.fxTable u
  | [], u, hu => by cases hu
  | (q, v) :: ps, u, hu => by
      rw [lentUnitsOf] at hu
      rcases List.mem_append.mp hu with hu | hu
      · split at hu
        · split at hu
          · exact relUnits_fx hcl _ u hu
          · cases hu
          · exact relUnits_fx hcl v u hu
        · cases hu
      · exact lentUnitsOf_fx hcl env ps u hu

theorem lentUnits_fx {p : Program} (hcl : summariesClosed p = true) {P : PanicSet} (ps : List (Param × Val)) :
    Hoare (fun _ => True) (lentUnits p ps)
      (fun us _ => ∀ u ∈ us, UnitFx p.fxTable u) (fun e _ => ∀ q, e = .panic q → Admits P q) := by
  unfold lentUnits
  exact Hoare.bind' Hoare.get' fun _ => Hoare.pure' fun _ _ => lentUnitsOf_fx hcl _ _

theorem liveOwnedUnits_fx {p : Program} (hcl : summariesClosed p = true) {P : PanicSet} :
    ∀ qs : List Param, Hoare (fun _ => True) (liveOwnedUnits p qs)
      (fun us _ => ∀ u ∈ us, UnitFx p.fxTable u) (fun e _ => ∀ q, e = .panic q → Admits P q)
  | [] => by rw [liveOwnedUnits]; exact Hoare.pure' fun _ _ u hu => by cases hu
  | q :: qs => by
      rw [liveOwnedUnits]
      refine Hoare.bind' (FxH.tt (P := P) (FxH.fx lookup_q)) fun b => ?_
      refine Hoare.bind' (liveOwnedUnits_fx hcl qs) fun us => Hoare.pure' fun _ h u hu => ?_
      rcases List.mem_append.mp hu with hu | hu
      · split at hu
        · cases hb : b.val with
          | none => rw [hb] at hu; cases hu
          | some v => rw [hb] at hu; exact relUnits_fx hcl v u hu
        · cases hu
      · exact h u hu

/-- `evalExpr` of a record expression yields a record of that name. -/
theorem evalExpr_record_val {cx : Ctx} {n : Nat} {nm : String} {fs : List (String × Expr)} :
    Hoare (fun _ => True) (evalExpr cx n (.record nm fs)) (fun v _ => ∃ fvs, v = .record nm fvs)
      (fun _ _ => True) := by
  cases n with
  | zero => rw [evalExpr]; exact Hoare.throw' fun _ _ => trivial
  | succ k =>
      rw [evalExpr]
      refine Hoare.bind' (R := fun _ _ => True) (Hoare.conseq hoare_triv (fun _ _ => trivial)
        (fun _ _ _ => trivial) (fun _ _ _ => trivial)) fun fvs => Hoare.pure' fun _ _ => ⟨fvs, rfl⟩

/-! ## Every computation, at every fuel -/

/-- Computations of fuel `n` have the effects the analysis gives them. -/
structure FxN (cx : Ctx) (n : Nat) : Prop where
  expr : ∀ e, FxH (exprPanics cx.prog.fxTable e) (evalExpr cx n e)
  args : ∀ es, FxH (argsPanics cx.prog.fxTable es) (evalArgs cx n es)
  fields : ∀ fs, FxH (fieldsPanics cx.prog.fxTable fs) (evalFields cx n fs)
  callArgs : ∀ as, FxH (argsPanics cx.prog.fxTable (Arg.values as)) (evalCallArgs cx n as)
  call : ∀ fn vs, FxH (fnPanics cx.prog.fxTable fn) (callFn cx n fn vs)
  block : ∀ b, FxH (blockPanics cx.prog.fxTable b) (execBlock cx n b)
  loop : ∀ c invs body, FxH (((exprPanics cx.prog.fxTable c).union (argsPanics cx.prog.fxTable invs)).union
    (blockPanics cx.prog.fxTable body)) (execWhile cx n c invs body)
  stmt : ∀ st, FxH (stmtPanics cx.prog.fxTable st) (execStmt cx n st)
  rel : ∀ fn vs, Sub (fnPanics cx.prog.fxTable fn) (cx.prog.fxTable.get releaseGw) →
    RelFx (relRaises cx.prog.fxTable) (callRelease cx n fn vs)

theorem fxN_zero (cx : Ctx) : FxN cx 0 where
  expr _ := by rw [evalExpr]; exact FxH.fuel'
  args _ := by rw [evalArgs]; exact FxH.fuel'
  fields _ := by rw [evalFields]; exact FxH.fuel'
  callArgs _ := by rw [evalCallArgs]; exact FxH.fuel'
  call _ _ := by rw [callFn]; exact FxH.fuel'
  block _ := by rw [execBlock]; exact FxH.fuel'
  loop _ _ _ := by rw [execWhile]; exact FxH.fuel'
  stmt _ := by rw [execStmt]; exact FxH.fuel'
  rel _ _ _ := by rw [callRelease]; exact Hoare.throw' fun _ _ q hq => by cases hq

section succ
variable {cx : Ctx} {n : Nat} (hcl : summariesClosed cx.prog = true) (ho : ReleaseTrusted cx) (ih : FxN cx n)
include hcl ho ih

theorem fx_args_succ : ∀ es, FxH (argsPanics cx.prog.fxTable es) (evalArgs cx (n + 1) es)
  | [] => by simp only [evalArgs]; exact FxH.pure' _
  | a :: as => by
      rw [evalArgs, argsPanics]
      exact FxH.bind' ((ih.expr a).mono Sub.ul) fun v =>
        FxH.bind' ((ih.args as).mono Sub.ur) fun vs => FxH.pure' _

theorem fx_fields_succ : ∀ fs, FxH (fieldsPanics cx.prog.fxTable fs) (evalFields cx (n + 1) fs)
  | [] => by simp only [evalFields]; exact FxH.pure' _
  | (f, e) :: fs => by
      rw [evalFields, fieldsPanics]
      exact FxH.bind' ((ih.expr e).mono Sub.ul) fun v =>
        FxH.bind' ((ih.fields fs).mono Sub.ur) fun _ => FxH.pure' _

theorem fx_callArgs_succ : ∀ as, FxH (argsPanics cx.prog.fxTable (Arg.values as)) (evalCallArgs cx (n + 1) as)
  | [] => by simp only [evalCallArgs]; exact FxH.pure' _
  | a :: as => by
      simp only [evalCallArgs]
      cases a with
      | value e =>
          have hv : Arg.values (.value e :: as) = e :: Arg.values as := rfl
          rw [hv, argsPanics]
          exact FxH.bind' ((ih.expr e).mono Sub.ul) fun v =>
            FxH.bind' ((ih.callArgs as).mono Sub.ur) fun _ => FxH.pure' _
      | loan x =>
          have hv : Arg.values (.loan x :: as) = Arg.values as := rfl
          rw [hv]
          exact FxH.bind' (FxH.fx readVar_q) fun v =>
            FxH.bind' (ih.callArgs as) fun _ => FxH.pure' _

theorem fx_expr_succ : ∀ e, FxH (exprPanics cx.prog.fxTable e) (evalExpr cx (n + 1) e) := by
  intro e
  cases e with
  | val v =>
      have : evalExpr cx (n + 1) (.val v) =
          (if v.fitsB = true then (pure v : M Val) else raise .allocationFailure) := by rw [evalExpr]
      rw [this]
      split
      · exact FxH.pure' _
      · exact FxH.raise' (.inr (by decide))
  | var x => rw [evalExpr]; exact FxH.fx readVar_q
  | prim op args =>
      rw [exprPanics]
      by_cases hab : (op = .and ∨ op = .or) ∧ args.length = 2
      · obtain ⟨hop, hl⟩ := hab
        match args, hl with
        | [a, b], _ =>
          have hset : (if op.grows = true then growthRaises else ({} : PanicSet)) = {} := by
            rcases hop with rfl | rfl <;> rfl
          rw [hset]
          have ha : Sub (exprPanics cx.prog.fxTable a)
              (({} : PanicSet).union (argsPanics cx.prog.fxTable [a, b])) :=
            (sub_args_mem (List.mem_cons_self ..)).r
          have hb : Sub (exprPanics cx.prog.fxTable b)
              (({} : PanicSet).union (argsPanics cx.prog.fxTable [a, b])) :=
            (sub_args_mem (List.mem_cons_of_mem _ (List.mem_cons_self ..))).r
          rcases hop with rfl | rfl <;> (rw [evalExpr]) <;>
            refine FxH.bind' ((ih.expr a).mono ha) fun v => ?_ <;>
            split <;> first
              | exact FxH.pure' _
              | exact (ih.expr b).mono hb
              | exact FxH.stuck' _
      · rw [evalExpr_prim_gen hab]
        exact FxH.bind' ((ih.args args).mono Sub.ur) fun vs => FxH.fx evalPrim_q
  | record name fs =>
      rw [evalExpr, exprPanics]
      exact FxH.bind' (ih.fields fs) fun fvs => FxH.pure' _
  | field r f =>
      rw [evalExpr, exprPanics]
      refine FxH.bind' (ih.expr r) fun v => ?_
      split
      · split
        · exact FxH.pure' _
        · exact FxH.stuck' _
      · exact FxH.stuck' _
  | inject t p =>
      rw [evalExpr, exprPanics]
      exact FxH.bind' (ih.expr p) fun v => FxH.pure' _
  | call f args =>
      rw [evalExpr, exprPanics]
      intro L
      refine Hoare.bind' (findFn_fx L) fun fn => Hoare.assume fun hf => ?_
      have rest : FxH ((callRaises.union (cx.prog.fxTable.get f)).union (argsPanics cx.prog.fxTable args)) (do
          let (r, _) ← callFn cx n fn (← evalArgs cx n args)
          match r with
          | some v => pure v
          | none => stuck s!"{f} returns no value") := by
        refine FxH.bind' ((ih.args args).mono Sub.ur) fun vs => ?_
        refine FxH.bind' (((ih.call fn vs).mono (fn_sub hcl hf)).mono Sub.ur.l) fun rp => ?_
        obtain ⟨r, fin⟩ := rp
        cases r with
        | some w => exact FxH.pure' _
        | none => exact FxH.stuck' _
      split
      · exact FxH.stuckThen _ L
      · exact rest L
  | callValue fe args i c =>
      rw [evalExpr, exprPanics]
      refine FxH.bind' ((ih.expr fe).mono Sub.ur.l) fun v => ?_
      split
      · rename_i f env
        intro L
        refine Hoare.bind' (checkFx_fx L) fun _ => Hoare.assume fun hfit => ?_
        refine Hoare.bind' (findFn_fx L) fun fn => Hoare.assume fun hf => ?_
        -- R-11-FNTYPE-3: the callee's effects are within the set the call names
        have hsub : Sub (fnPanics cx.prog.fxTable fn)
            (((ambientRaises.union (FnPanics.toSet i c)).union (exprPanics cx.prog.fxTable fe)).union
              (argsPanics cx.prog.fxTable args)) :=
          ((fn_sub hcl hf).trans (Sub.ofFits hfit)).trans Sub.ur.l.l
        refine FxH.bind' ((ih.args args).mono Sub.ur) (fun vs => ?_) L
        refine FxH.bind' ((ih.call fn _).mono hsub) fun rp => ?_
        obtain ⟨r, fin⟩ := rp
        cases r with
        | some w => exact FxH.pure' _
        | none => exact FxH.stuck' _
      · exact FxH.stuck' _
  | gateway g args =>
      rw [evalExpr, exprPanics]
      exact FxH.bind' ((ih.args args).mono Sub.ur) fun vs =>
        FxH.ofTT (by simp [PanicSet.union]) gatewayStep_fx
  | «opaque» ty args w t o c sc i cv => rw [evalExpr_opaque]; exact FxH.stuck' _

/-- A `require`, `ensure` or invariant list: each condition within the list's effects. -/
theorem fx_checks {P : PanicSet} (cs : List Expr) (hP : Sub (argsPanics cx.prog.fxTable cs) P) (msg : String) :
    FxH P (forIn cs PUnit.unit fun c _ => do
      match ← evalExpr cx n c with
      | .bool true => pure ()
      | .bool false => raise .assertError
      | _ => stuck msg
      pure (ForInStep.yield PUnit.unit)) := by
  refine FxH.forIn' fun c hc => FxH.bind' ((ih.expr c).mono ((sub_args_mem hc).trans hP)) fun v => ?_
  split
  · exact FxH.pure' _
  · exact FxH.raiseThen (.inl (by decide))
  · exact FxH.stuckThen _

theorem fx_loop_succ : ∀ c invs body, FxH (((exprPanics cx.prog.fxTable c).union
    (argsPanics cx.prog.fxTable invs)).union (blockPanics cx.prog.fxTable body))
    (execWhile cx (n + 1) c invs body) := by
  intro c invs body
  rw [execWhile]
  refine FxH.bind' (fx_checks hcl ho ih invs Sub.ur.l _) fun _ => ?_
  refine FxH.bind' ((ih.expr c).mono Sub.ul.l) fun v => ?_
  split
  · exact FxH.pure' _
  · refine FxH.attemptBind id (FxH.withScope' ((ih.block body).mono Sub.ur)) fun r hr => ?_
    rcases r with e | u
    · cases e with
      | next => exact ih.loop c invs body
      | exit => exact FxH.pure' _
      | panic p => exact FxH.throw' fun q hq => by cases hq; exact hr p rfl
      | ret v => exact FxH.throw' fun _ h => by cases h
      | fatal => exact FxH.throw' fun _ h => by cases h
      | stuck m => exact FxH.throw' fun _ h => by cases h
      | fuel => exact FxH.throw' fun _ h => by cases h
    · exact ih.loop c invs body
  · exact FxH.stuck' _

theorem fx_call_succ : ∀ fn vs, FxH (fnPanics cx.prog.fxTable fn) (callFn cx (n + 1) fn vs) := by
  intro fn vs
  have hend : ∀ res, FxH (fnBasePanics cx.prog.fxTable fn) (endPhase cx n fn res) := fun res => by
    unfold endPhase
    have rest : FxH (fnBasePanics cx.prog.fxTable fn) (do
        forIn fn.ensure PUnit.unit fun c _ => do
          match ← evalExpr cx n c with
          | .bool true => pure ()
          | .bool false => raise .assertError
          | _ => stuck "ensure is not Boolean"
          pure (ForInStep.yield PUnit.unit)
        let finals ← (fn.params.filter (·.isMutable)).mapM (readVar ·.name)
        pure (res, finals)) :=
      FxH.bind' (fx_checks hcl ho ih fn.ensure Sub.ur _) fun _ =>
        FxH.bind' (FxH.mapM' fun _ _ => FxH.fx readVar_q) fun _ => FxH.pure' _
    split
    · exact FxH.bind' (FxH.fx declare_q) fun _ => rest
    · exact rest
  have hinner : FxH (fnBasePanics cx.prog.fxTable fn) (callInner cx n fn vs) := by
    unfold callInner
    refine FxH.bind' (FxH.fx bindParams_q) fun _ => ?_
    refine FxH.bind' (fx_checks hcl ho ih fn.require Sub.ul.l _) fun _ => ?_
    refine FxH.attemptBind id ((ih.block fn.body).mono Sub.ur.l) fun rb hr => ?_
    dsimp only
    split
    · split
      · rw [pure_bind]; exact hend none
      · exact FxH.stuckThen _
    · split
      · refine FxH.bind' (FxH.fx conform_q) fun _ => FxH.bind' (FxH.fx checkPos_q) fun _ => ?_
        rw [pure_bind]; exact hend (some _)
      · exact FxH.stuckThen _
    · exact FxH.stuckThen _
    · exact FxH.stuckThen _
    · rename_i e _ _ _
      exact FxH.bind' (FxH.throw' fun q hq => by cases hq; exact hr q rfl) fun _ => hend _
  rw [callFn_eq]
  split
  · exact FxH.stuckThen _
  refine FxH.bind' ?_ fun _ => ?_
  · -- `StackExhausted` releases the lent argument units (#811): within `relRaises`
    unfold stackMut
    by_cases hc : fn.params.any (fun q => q.isMutable && q.ty.hasHandle) = true
    · rw [if_pos hc, fnPanics, if_pos hc]
      have hst : ∀ u, UnitFx cx.prog.fxTable u →
          RelFx (relRaises cx.prog.fxTable) (relStepOf cx (callRelease cx n) u) := by
        intro u hu
        cases u with
        | handle _ => exact releaseId_relFx ho
        | call fn vs => exact ih.rel fn vs hu
      refine FxH.ofTT (by simp [PanicSet.union, relRaises, releaseRaises]) ?_
      refine Hoare.bind' Hoare.get' fun st => ?_
      split
      · refine Hoare.bind' (Hoare.conseq (releaseUnwind_fxG _ _ fun u hu => hst u (lentUnitsOf_fx hcl _ _ u hu))
          (fun _ _ => trivial) (fun p' _ h => h) (fun _ _ h q' hq' => Sub.ur.adm _ (h q' hq'))) fun p' => ?_
        exact Hoare.intro fun s3 h3 => Hoare.throw' fun _ _ q' hq' => by
          cases hq'; exact Admits.head_eq h3 (Admits.ambient (by decide))
      · exact Hoare.pure' fun _ _ => trivial
    · rw [if_neg hc]; exact FxH.pure' _
  refine FxH.frameCall' ?_
  -- the unwind of the `mutable` parameters on a panic (#811): within `relRaises`
  by_cases hc : fn.params.any (fun q => q.isMutable && q.ty.hasHandle) = true
  · have hst : ∀ u, UnitFx cx.prog.fxTable u →
        RelFx (relRaises cx.prog.fxTable) (relStepOf cx (callRelease cx n) u) := by
      intro u hu
      cases u with
      | handle _ => exact releaseId_relFx ho
      | call fn vs => exact ih.rel fn vs hu
    rw [fnPanics, if_pos hc, unwindMut, if_pos hc]
    refine FxH.attemptBind (B := fnBasePanics cx.prog.fxTable fn) (fun h => by
        simp [PanicSet.union, relRaises, releaseRaises] at h) hinner fun r hr => ?_
    refine FxH.ofTT (by simp [PanicSet.union, relRaises, releaseRaises]) ?_
    cases r with
    | ok a => exact Hoare.pure' fun _ _ => trivial
    | error e =>
      cases e with
      | panic q =>
        dsimp only
        refine Hoare.bind' (lentUnits_fx hcl _) fun us => Hoare.intro fun s2 h2 => ?_
        refine Hoare.bind' (Hoare.conseq (releaseUnwind_fxG q us fun u hu => hst u (h2 u hu))
          (fun _ _ => trivial) (fun p' _ h => h) (fun _ _ h q' hq' => Sub.ur.adm _ (h q' hq'))) fun p' => ?_
        exact Hoare.intro fun s3 h3 => Hoare.throw' fun _ _ q' hq' => by
          cases hq'; exact Sub.ul.adm _ (Admits.head_eq h3 (hr q rfl))
      | _ => exact Hoare.throw' fun _ _ q' hq' => by cases hq'
  · have hc' : fn.params.any (fun q => q.isMutable && q.ty.hasHandle) = false := by simpa using hc
    rw [fnPanics, if_neg hc, unwindMut_of_none _ hc']
    exact hinner

/-- The release step at fuel `n` on a release unit of a value. -/
theorem relUnits_step : ∀ v, ∀ u ∈ Val.relUnits cx.prog v,
    RelFx (relRaises cx.prog.fxTable) (relStepOf cx (callRelease cx n) u) := by
  intro v u hu
  have hu := relUnits_fx hcl v u hu
  cases u with
  | handle _ => exact releaseId_relFx ho
  | call fn vs => exact ih.rel fn vs hu

/-- A release call (R-15-WITH-13, R-15-WITH-14, R-15-WITH-20): its body's panics are within the
release entry; `StackExhausted` and the releases of its unwind are within `relRaises`. -/
theorem fx_rel_succ : ∀ fn vs, Sub (fnPanics cx.prog.fxTable fn) (cx.prog.fxTable.get releaseGw) →
    RelFx (relRaises cx.prog.fxTable) (callRelease cx (n + 1) fn vs) := by
  intro fn vs hfn
  have hst : ∀ u, UnitFx cx.prog.fxTable u →
      RelFx (relRaises cx.prog.fxTable) (relStepOf cx (callRelease cx n) u) := by
    intro u hu
    cases u with
    | handle _ => exact releaseId_relFx ho
    | call fn vs => exact ih.rel fn vs hu
  have hB : Sub (blockPanics cx.prog.fxTable fn.body) (relRaises cx.prog.fxTable) :=
    ((Sub.ur.l.trans (fnBase_sub _ fn)).trans hfn).trans Sub.ur
  rw [callRelease]
  split
  · exact Hoare.bind' (R := fun _ _ => False) (Hoare.stuck' fun _ _ _ h => by cases h) fun _ _ h => h.elim
  refine Hoare.bind' (Hoare.post Hoare.get' fun _ _ _ => trivial) fun st => ?_
  split
  · refine Hoare.map' (Hoare.post (releaseUnwind_fxG _ _ fun u hu => hst u (relUnitsList_fx hcl vs u hu))
      fun p' _ h p hp => ?_)
    cases hp; exact Admits.head_eq h (Admits.ambient (by decide))
  refine Hoare.frameCall' (fun s0 _ _ => ?_) (fun _ _ _ q hq => by cases hq; exact Admits.ambient (by decide))
  refine Hoare.conseq (P := fun _ => True) (Q := fun q _ => ∀ p, q = some p → Admits (relRaises cx.prog.fxTable) p)
    (E := fun e _ => ∀ q, e = .panic q → Admits (relRaises cx.prog.fxTable) q) ?_ (fun _ _ => trivial)
    (fun _ _ h => h) (fun _ _ h => h)
  refine Hoare.bind' (FxH.tt (FxH.fx bindRelease_q)) fun _ => ?_
  refine Hoare.bind' (R := fun rb _ => ∀ q, rb = .error (.panic q) → Admits (relRaises cx.prog.fxTable) q)
    (Hoare.attempt' (Hoare.conseq (FxH.tt (ih.block fn.body)) (fun _ h => h) (fun _ _ _ q hq => by cases hq)
      (fun _ _ h q hq => hB.adm q (h q (by cases hq; rfl))))) fun rb => Hoare.intro fun s1 h1 => ?_
  cases rb with
  | ok u =>
    dsimp only
    refine Hoare.pre (P := fun _ => True) ?_ fun _ _ => trivial
    refine Hoare.bind' (Hoare.forIn' (I := fun _ => True) fun q _ => ?_) fun _ =>
      Hoare.pure' fun _ _ p hp => by cases hp
    refine Hoare.bind' (FxH.tt (FxH.fx lookup_q)) fun b => ?_
    split
    · exact Hoare.bind' (R := fun _ _ => False) (Hoare.stuck' fun _ _ _ h => by cases h) fun _ _ h => h.elim
    · exact Hoare.pure' fun _ _ => trivial
  | error e =>
    cases e with
    | panic p =>
      dsimp only
      refine Hoare.pre (Hoare.bind' (liveOwnedUnits_fx hcl _) fun us => Hoare.intro fun s2 h2 =>
        Hoare.map' (Hoare.conseq (releaseUnwind_fxG p us fun u hu => hst u (h2 u hu)) (fun _ _ => trivial)
          (fun p' _ h q hq => by cases hq; exact Admits.head_eq h (h1 p rfl)) (fun _ _ h => h)))
        fun _ _ => trivial
    | ret v => exact Hoare.stuck' fun _ _ q hq => by cases hq
    | exit => exact Hoare.stuck' fun _ _ q hq => by cases hq
    | next => exact Hoare.stuck' fun _ _ q hq => by cases hq
    | fatal => exact Hoare.throw' fun _ _ q hq => by cases hq
    | stuck m => exact Hoare.throw' fun _ _ q hq => by cases hq
    | fuel => exact Hoare.throw' fun _ _ q hq => by cases hq

theorem fx_stmt_succ : ∀ st, FxH (stmtPanics cx.prog.fxTable st) (execStmt cx (n + 1) st) := by
  intro st
  cases st with
  | decl x t e =>
      rw [execStmt, stmtPanics]
      exact FxH.bind' (ih.expr e) fun _ => FxH.bind' (FxH.fx conform_q) fun v =>
        FxH.bind' (FxH.fx checkPos_q) fun _ => FxH.fx declare_q
  | assign x e =>
      rw [execStmt, stmtPanics]
      refine FxH.bind' (FxH.fx lookup_q) fun b => ?_
      dsimp only
      split
      · split
        · exact FxH.stuckThen _
        · exact FxH.bind' (ih.expr e) fun _ => FxH.bind' (FxH.fx conform_q) fun v =>
            FxH.bind' (FxH.fx checkPos_q) fun _ => FxH.fx setVal_q
      · exact FxH.stuck' _
  | loanCall f args =>
      rw [execStmt, stmtPanics]
      intro L
      refine Hoare.bind' (findFn_fx L) fun fn => Hoare.assume fun hf => ?_
      refine FxH.bind' (FxH.fx checkModes_q) (fun _ => ?_) L
      refine FxH.bind' ((ih.callArgs args).mono Sub.ur) fun vs => ?_
      dsimp only
      refine FxH.attemptBind id (((ih.call fn vs).mono (fn_sub hcl hf)).mono Sub.ur.l) fun r hr => ?_
      cases r with
      | ok p =>
          obtain ⟨res, finals⟩ := p
          dsimp only
          refine FxH.bind' (FxH.forIn' fun xv _ => ?_) fun _ => FxH.pure' _
          refine FxH.bind' (FxH.fx lookup_q) fun b => ?_
          split
          · exact FxH.bind' (FxH.fx conform_q) fun _ => FxH.bind' (FxH.fx setVal_q) fun _ => FxH.pure' _
          · exact FxH.stuckThen _
      | error e =>
          try dsimp only
          cases e with
          | panic p =>
              refine FxH.bind' (FxH.forIn' fun x _ => FxH.bind' (FxH.fx setVal_q) fun _ => FxH.pure' _)
                fun _ => ?_
              exact FxH.throw' fun q hq => by cases hq; exact hr p rfl
          | _ => exact FxH.throw' fun _ h => by cases h
  | cond c t f =>
      rw [execStmt, stmtPanics]
      refine FxH.bind' ((ih.expr c).mono Sub.ul) fun v => ?_
      split
      · exact FxH.withScope' ((ih.block t).mono Sub.ul.r)
      · exact FxH.withScope' ((ih.block f).mono Sub.ur.r)
      · exact FxH.stuck' _
  | case scr arms =>
      rw [execStmt, stmtPanics]
      refine FxH.bind' ((ih.expr scr).mono Sub.ul) fun v => ?_
      split
      · rename_i bound body hfs
        obtain ⟨⟨p, b⟩, hm, hp⟩ := List.exists_of_findSome?_eq_some hfs
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hp
        obtain ⟨_, _, _, rfl⟩ := hp
        have hb : Sub (blockPanics cx.prog.fxTable b)
            ((exprPanics cx.prog.fxTable scr).union (armsPanics cx.prog.fxTable arms)) := (sub_arms_mem hm).r
        refine FxH.withScope' ?_
        dsimp only
        split
        · exact FxH.bind' (FxH.fx declare_q) fun _ => (ih.block _).mono hb
        · exact (ih.block _).mono hb
      · exact FxH.stuck' _
  | «while» c invs body => rw [execStmt, stmtPanics]; exact ih.loop c invs body
  | exit => rw [execStmt]; exact FxH.throw' fun _ h => by cases h
  | next => rw [execStmt]; exact FxH.throw' fun _ h => by cases h
  | ret e =>
      rw [execStmt, stmtPanics]
      exact FxH.bind' (ih.expr e) fun v => FxH.throw' fun _ h => by cases h
  | raise g =>
      rw [execStmt, stmtPanics]; unfold raise
      intro L
      refine FxH.throw' (fun q hq => ?_) L
      cases hq
      exact .inr (.inr (.inl (by simp)))
  | panic e r site =>
      rw [execStmt, stmtPanics]
      unfold payloadAt
      intro L
      refine Hoare.bind' (R := fun v s => Lg _ L s ∧
          ∀ nm fs, e = .record nm fs → ∃ fvs, v = .record nm fvs)
        (FxH.withPost ((ih.expr e).mono Sub.ul) ?_ L) fun v => Hoare.assume fun hv => ?_
      · cases e
        case record nm fs =>
          exact Hoare.post evalExpr_record_val fun v _ ⟨fvs, h⟩ nm' fs' he => by cases he; exact ⟨fvs, h⟩
        all_goals exact Hoare.post hoare_triv fun _ _ _ _ _ he => by cases he
      rcases payloadSig_cases r v with hp | ⟨m, hp⟩ | ⟨hr, hp⟩
      · have hne : (r == some endedNm) = false := by
          unfold payloadSig at hp
          by_cases h : (r == some endedNm) = true
          · simp [h] at hp
          · simpa using h
        have hok : payloadOk r v = true := by
          unfold payloadSig at hp
          simp only [hne, Bool.false_eq_true, ↓reduceIte] at hp
          split at hp
          · assumption
          · cases hp
        rw [hp]
        refine FxH.throw' (fun q hq => ?_) L
        cases hq
        unfold Admits
        rw [Panic.head_atSite]
        show _ ∨ _
        cases e
        case record nm fs =>
          obtain ⟨fvs, rfl⟩ := hv nm fs rfl
          exact .inr ⟨nm, fvs, rfl, mem_union_list.mpr (.inr (by simp [payloadPanics, hne]))⟩
        -- a payload whose `panic` names its record type: evaluation checked it is that record
        all_goals
          cases r with
          | none => exact .inl (by simp [PanicSet.union, payloadPanics, hne])
          | some R =>
            cases v with
            | record n fvs =>
              simp only [payloadOk, beq_iff_eq] at hok
              subst hok
              exact .inr ⟨n, fvs, rfl, mem_union_list.mpr (.inr (by simp [payloadPanics, hne]))⟩
            | _ => simp [payloadOk] at hok
      · rw [hp]; exact FxH.throw' (fun q hq => by cases hq) L
      · rw [hp]
        refine FxH.throw' (fun q hq => ?_) L
        cases hq
        unfold Admits
        rw [Panic.head_atSite]
        exact Or.inr (Or.inl (by decide))
  | «try» body hs =>
      rw [execStmt, stmtPanics]
      refine FxH.attemptBind (B := blockPanics cx.prog.fxTable body)
        (fun h => by
          simp only [PanicSet.union, Bool.or_eq_false_iff, minus_impure] at h; exact h.1)
        (FxH.withScope' (ih.block body)) fun r hr => ?_
      rcases r with e | u
      · cases e with
        | panic p =>
            dsimp only
            split
            · rename_i c x hb hfh
              have hm := findHandler_mem hfh
              exact FxH.withScope' (FxH.bind' (FxH.fx declare_q) fun _ =>
                (ih.block _).mono (sub_handlers_mem hm).r)
            · exact FxH.throw' fun q hq => by
                cases hq; exact Sub.ul.adm _ (Admits.minus (hr p rfl) ‹_›)
        | _ => exact FxH.throw' fun _ h => by cases h
      · exact FxH.pure' _
  | «with» h t e body =>
      rw [execStmt, stmtPanics]
      refine FxH.bind' ((ih.expr e).mono Sub.ul.l) fun v0 => ?_
      refine FxH.bind' (FxH.fx conform_q) fun v => ?_
      refine FxH.bind' (FxH.fx moveAll_q) fun _ => ?_
      refine FxH.withScope' ?_
      refine FxH.bind' (FxH.fx declare_q) fun _ => ?_
      refine FxH.attemptBind (B := blockPanics cx.prog.fxTable body) (fun h => by
          simp [PanicSet.union, relRaises, releaseRaises] at h) (ih.block body) fun r hr => ?_
      exact FxH.ofTT (by simp [PanicSet.union, relRaises, releaseRaises])
        (withExit_fxG (relUnits_step hcl ho ih) Sub.ur fun q hq => Sub.ur.l.adm _ (hr q hq))
  | move dst src =>
      rw [execStmt]
      refine FxH.bind' (FxH.fx lookup_q) fun b => ?_
      split
      · exact FxH.bind' (FxH.fx declare_q) fun _ => FxH.fx setVal_q
      · exact FxH.stuck' _
  | release h =>
      rw [execStmt, stmtPanics]
      refine FxH.ofTT (by simp [PanicSet.union, relRaises, releaseRaises]) ?_
      refine Hoare.bind' (FxH.tt (FxH.fx lookup_q)) fun b => ?_
      split
      · try dsimp only
        split
        · refine Hoare.bind' (releaseAll_fxG _ (relUnits_step hcl ho ih _)) fun q =>
            Hoare.intro fun s0 h0 => ?_
          refine Hoare.bind' (Hoare.pre (FxH.tt (P := relRaises cx.prog.fxTable) (FxH.fx setVal_q))
            fun _ _ => trivial) fun _ => ?_
          cases q with
          | none => exact Hoare.pure' fun _ _ => trivial
          | some p => exact Hoare.throw' fun _ _ q hq => by cases hq; exact h0 p rfl
        · exact Hoare.bind' (R := fun _ _ => False) (Hoare.stuck' fun _ _ _ h => by cases h) fun _ _ h => h.elim
      · exact Hoare.stuck' fun _ _ _ h => by cases h
  | mapRelease m k =>
      rw [execStmt, stmtPanics]
      refine FxH.bind' ((ih.expr k).mono Sub.ul) fun kv => ?_
      refine FxH.mono Sub.ur ?_
      refine FxH.ofTT (by simp [PanicSet.union, relRaises, releaseRaises]) ?_
      refine Hoare.bind' (FxH.tt (FxH.fx lookup_q)) fun b => ?_
      split
      · split
        · exact Hoare.pure' fun _ _ => trivial
        · refine Hoare.bind' (Hoare.pre (FxH.tt (P := relRaises cx.prog.fxTable) (FxH.fx setVal_q))
            fun _ _ => trivial) fun _ => ?_
          refine Hoare.bind' (releaseAll_fxG _ (relUnits_step hcl ho ih _)) fun q =>
            Hoare.intro fun s0 h0 => ?_
          cases q with
          | none => exact Hoare.pure' fun _ _ => trivial
          | some p => exact Hoare.throw' fun _ _ q hq => by cases hq; exact h0 p rfl
      · exact Hoare.stuck' fun _ _ _ h => by cases h
  | mapClear m =>
      rw [execStmt, stmtPanics]
      refine FxH.ofTT (by simp [PanicSet.union, relRaises, releaseRaises]) ?_
      refine Hoare.bind' (FxH.tt (FxH.fx lookup_q)) fun b => ?_
      split
      · refine Hoare.bind' (Hoare.pre (FxH.tt (P := relRaises cx.prog.fxTable) (FxH.fx setVal_q))
          fun _ _ => trivial) fun _ => ?_
        refine Hoare.bind' (releaseAll_fxG _ (relUnits_step hcl ho ih _)) fun q =>
          Hoare.intro fun s0 h0 => ?_
        cases q with
        | none => exact Hoare.pure' fun _ _ => trivial
        | some p => exact Hoare.throw' fun _ _ q hq => by cases hq; exact h0 p rfl
      · exact Hoare.stuck' fun _ _ _ h => by cases h
  | mapMerge a b f =>
      rw [execStmt, stmtPanics]
      refine FxH.ofTT (by simp [PanicSet.union, relRaises, releaseRaises]) ?_
      refine Hoare.bind' (FxH.tt (FxH.fx lookup_q)) fun _ => ?_
      split
      · refine Hoare.bind' (FxH.tt (FxH.fx lookup_q)) fun _ => ?_
        split
        · refine Hoare.bind' findFn_tt fun fn => Hoare.intro fun s0 hf => Hoare.pre ?_ fun _ _ => trivial
          have tail : ∀ es, Hoare (fun _ => True) (do
              mergeAll a b (fun k va vb => do
                  let (r, _) ← callFn cx n fn [k, va, vb]
                  match r with
                  | some v => pure v
                  | none => stuck s!"{f} returns no value")
                (relStepOf cx (callRelease cx n)) (Val.relUnits cx.prog) es
              setVal b none) (fun _ _ => True) (PE ((callRaises.union (cx.prog.fxTable.get f)).union
                (relRaises cx.prog.fxTable))) := fun es => by
            refine Hoare.bind' (mergeAll_tt (fun k va vb => ?_) (fun v u hu => ?_) es) fun _ =>
              FxH.tt (FxH.fx setVal_q)
            · refine Hoare.bind' (FxH.tt (((ih.call fn [k, va, vb]).mono (fn_sub hcl hf)).mono Sub.ur.l))
                fun rp => ?_
              obtain ⟨r, _⟩ := rp
              cases r with
              | some w => exact Hoare.pure' fun _ _ => trivial
              | none => exact Hoare.stuck' fun _ _ _ h => by cases h
            · exact Hoare.conseq (relUnits_step hcl ho ih v u hu) (fun _ h => h)
                (fun q _ h p hp => Sub.ur.adm _ (h p hp)) (fun e _ h q hq => Sub.ur.adm _ (h q hq))
          dsimp only
          split
          · exact Hoare.bind' (Hoare.stuck' fun _ _ _ h => by cases h) fun _ => tail _
          · exact tail _
        · exact Hoare.stuck' fun _ _ _ h => by cases h
      · exact Hoare.stuck' fun _ _ _ h => by cases h
  | mapPut m k x =>
      rw [execStmt, stmtPanics]
      refine FxH.bind' ((ih.expr k).mono Sub.ul) fun kv => ?_
      refine FxH.mono Sub.ur ?_
      refine FxH.ofTT (by simp [PanicSet.union, relRaises, releaseRaises]) ?_
      refine Hoare.bind' (FxH.tt (FxH.fx lookup_q)) fun b => ?_
      split
      · split
        rotate_left
        · exact Hoare.stuck' fun _ _ _ h => by cases h
        refine Hoare.bind' (FxH.tt (FxH.fx conform_q)) fun _ => ?_
        refine Hoare.bind' (FxH.tt (FxH.fx lookup_q)) fun bx => ?_
        split
        · split
          · refine Hoare.bind' (FxH.tt (FxH.fx evalPrim_q)) fun mv => ?_
            exact Hoare.bind' (FxH.tt (FxH.fx setVal_q)) fun _ => FxH.tt (FxH.fx setVal_q)
          · refine Hoare.bind' (FxH.tt (FxH.fx setVal_q)) fun _ => ?_
            refine Hoare.bind' (Hoare.pre (FxH.tt (P := relRaises cx.prog.fxTable) (FxH.fx setVal_q))
              fun _ _ => trivial) fun _ => ?_
            refine Hoare.bind' (releaseAll_fxG _ (relUnits_step hcl ho ih _)) fun q =>
              Hoare.intro fun s0 h0 => ?_
            cases q with
            | none => exact Hoare.pure' fun _ _ => trivial
            | some p => exact Hoare.throw' fun _ _ q hq => by cases hq; exact h0 p rfl
        · exact Hoare.stuck' fun _ _ _ h => by cases h
      · exact Hoare.stuck' fun _ _ _ h => by cases h
  | withMatch src x success error failure =>
      rw [execStmt, stmtPanics]
      refine FxH.bind' (FxH.fx lookup_q) fun b => ?_
      split
      · split
        · split
          · refine FxH.bind' (FxH.fx setVal_q) fun _ => ?_
            split
            · refine FxH.withScope' (FxH.bind' (FxH.fx declare_q) fun _ => ?_)
              refine FxH.attemptBind (B := blockPanics cx.prog.fxTable success) (fun h => by
                  simp [PanicSet.union, relRaises, releaseRaises] at h) (ih.block success) fun r hr => ?_
              exact FxH.ofTT (by simp [PanicSet.union, relRaises, releaseRaises])
                (withExit_fxG (relUnits_step hcl ho ih) Sub.ur fun q hq => Sub.ul.l.adm _ (hr q hq))
            · refine FxH.withScope' ?_
              split
              · exact FxH.bind' (FxH.fx declare_q) fun _ => (ih.block failure).mono Sub.ur.l
              · exact (ih.block failure).mono Sub.ur.l
              · exact FxH.bind' (FxH.stuck' _) fun _ => (ih.block failure).mono Sub.ur.l
          · exact FxH.stuck' _
        · exact FxH.stuck' _
      · exact FxH.stuck' _
  | mapTake x m k body =>
      rw [execStmt, stmtPanics]
      refine FxH.bind' ((ih.expr k).mono Sub.ul.l) fun kv => FxH.bind' (FxH.fx lookup_q) fun b => ?_
      split
      · split
        · split
          · refine FxH.bind' (FxH.fx setVal_q) fun _ => ?_
            refine FxH.withScope' ?_
            refine FxH.bind' (FxH.fx declare_q) fun _ => ?_
            refine FxH.attemptBind (B := blockPanics cx.prog.fxTable body) (fun h => by
                simp [PanicSet.union, relRaises, releaseRaises] at h) (ih.block body) fun r hr => ?_
            exact FxH.ofTT (by simp [PanicSet.union, relRaises, releaseRaises])
              (withExit_fxG (relUnits_step hcl ho ih) Sub.ur fun q hq => Sub.ur.l.adm _ (hr q hq))
          · refine FxH.withScope' ?_
            refine FxH.bind' (FxH.fx declare_q) fun _ => ?_
            refine FxH.attemptBind (B := blockPanics cx.prog.fxTable body) (fun h => by
                simp [PanicSet.union, relRaises, releaseRaises] at h) (ih.block body) fun r hr => ?_
            exact FxH.ofTT (by simp [PanicSet.union, relRaises, releaseRaises])
              (withExit_fxG (relUnits_step hcl ho ih) Sub.ur fun q hq => Sub.ur.l.adm _ (hr q hq))
        · exact FxH.stuck' _
      · exact FxH.stuck' _
  | «opaque» es as w => rw [execStmt]; exact FxH.stuck' _
  | opaqueBlock b => rw [execStmt]; exact FxH.stuck' _

theorem fx_block_succ : ∀ b, FxH (blockPanics cx.prog.fxTable b) (execBlock cx (n + 1) b)
  | [] => by simp only [execBlock]; exact FxH.pure' _
  | s :: ss => by
      rw [execBlock, blockPanics]
      exact FxH.bind' ((ih.stmt s).mono Sub.ul) fun _ => (ih.block ss).mono Sub.ur

end succ

theorem fxN_succ {cx : Ctx} {n : Nat} (hcl : summariesClosed cx.prog = true) (ho : ReleaseTrusted cx)
    (ih : FxN cx n) : FxN cx (n + 1) where
  expr := fx_expr_succ hcl ho ih
  args := fx_args_succ hcl ho ih
  fields := fx_fields_succ hcl ho ih
  callArgs := fx_callArgs_succ hcl ho ih
  call := fx_call_succ hcl ho ih
  block := fx_block_succ hcl ho ih
  loop := fx_loop_succ hcl ho ih
  stmt := fx_stmt_succ hcl ho ih
  rel := fx_rel_succ hcl ho ih

/-- **The effect analysis is sound**, at every fuel. -/
theorem fxN {cx : Ctx} (hcl : summariesClosed cx.prog = true) (ho : ReleaseTrusted cx) :
    ∀ n, FxN cx n
  | 0 => fxN_zero cx
  | n + 1 => fxN_succ hcl ho (fxN hcl ho n)

namespace Effects

/-- **A call of a function ends within its effects** (R-15-TRY-1, R-00-PURITY-5): in a program
whose effect table is closed (as `accepts` checks), under the trust premise for releases, every
panic a call of `fn` ends in is one `fnPanics` admits, and a call of a pure function takes no oracle
step. -/
theorem callFn_fx {cx : Ctx} (hcl : summariesClosed cx.prog = true) (ho : ReleaseTrusted cx)
    (n : Nat) (fn : Fn) (vs : List Val) : FxH (fnPanics cx.prog.fxTable fn) (callFn cx n fn vs) :=
  (fxN hcl ho n).call fn vs

/-- Every statement ends within its effects; in particular a `try` lets out only what its handlers
do not catch (`PanicSet.minus`, R-15-TRY-4) and what they raise. -/
theorem stmt_fx {cx : Ctx} (hcl : summariesClosed cx.prog = true) (ho : ReleaseTrusted cx)
    (n : Nat) (st : Stmt) : FxH (stmtPanics cx.prog.fxTable st) (execStmt cx n st) :=
  (fxN hcl ho n).stmt st

/-- A value of a function type (in the sense of T1's `WT`, which every binding and expression value
of an accepted program keeps) is a closure of a function of the program whose effects fit the
type's: the creation check `closureFits`, carried along `fits` (`PanicSet.fitsFx_trans`). -/
theorem wt_fn_fx {p : Program} {ps : List Ty} {r : Ty} {i : Bool} {c : FnPanics} {v : Val}
    (h : WT p (.fn ps r i c) v) :
    ∃ f env fn, v = .closure f env ∧ p.fns.find? (·.name == f) = some fn ∧
      (p.fxTable.get f).fitsFx i c = true := by
  cases h with
  | fn fn _ _ h1 _ _ _ _ _ _ _ _ h10 => exact ⟨_, _, fn, rfl, h1, h10⟩

theorem summariesClosed_of_accepts {p : Program} (hacc : accepts p = true) : summariesClosed p = true := by
  unfold accepts at hacc
  split at hacc
  · exact hacc
  · cases hacc

/-- **A call through a function value raises only what its type declares** (R-11-FNTYPE-2,
R-11-FNTYPE-3): calling the closure `closure f env`, a value of `function(ps) return r` with effects
`i`, `c` that the program created at that type (`WT`), ends in a panic its type admits — a member
of the type's panic clause (any, for `panics any`), an ambient group (`StackExhausted`,
`AllocationFailure`), or an uncatchable one (logic, fatal) — and, when the type is pure, takes
no oracle step. -/
theorem callValue_fx {cx : Ctx} (hacc : accepts cx.prog = true) (ho : ReleaseTrusted cx)
    {ps : List Ty} {r : Ty} {i : Bool} {c : FnPanics} {f : String} {env : Val}
    (hw : WT cx.prog (.fn ps r i c) (.closure f env)) {fn : Fn}
    (hfn : cx.prog.fns.find? (·.name == f) = some fn) (n : Nat) (vs : List Val) :
    FxH (FnPanics.toSet i c) (callFn cx n fn (env :: vs)) := by
  have hcl := summariesClosed_of_accepts hacc
  obtain ⟨f', env', fn', he, hf', hfit⟩ := wt_fn_fx hw
  cases he
  exact (callFn_fx hcl ho n fn _).mono ((fn_sub hcl hfn).trans (Sub.ofFits hfit))

/-- `callValue_fx` on one run: every panic the call ends in is one the type admits, and through a
value of a pure type (`i = false`) the gateway log is unchanged. -/
theorem callValue_sound {cx : Ctx} (hacc : accepts cx.prog = true) (ho : ReleaseTrusted cx)
    {ps : List Ty} {r : Ty} {i : Bool} {c : FnPanics} {f : String} {env : Val}
    (hw : WT cx.prog (.fn ps r i c) (.closure f env)) {fn : Fn}
    (hfn : cx.prog.fns.find? (·.name == f) = some fn) (n : Nat) (vs : List Val) (s : St) :
    (∀ q, ((ExceptT.run (callFn cx n fn (env :: vs))).run s).1 = .error (.panic q) →
        Admits (FnPanics.toSet i c) q) ∧
      (i = false → ((ExceptT.run (callFn cx n fn (env :: vs))).run s).2.gwLog = s.gwLog) := by
  have h := callValue_fx hacc ho hw hfn n vs s.gwLog s (fun _ => rfl)
  revert h
  generalize (ExceptT.run (callFn cx n fn (env :: vs))).run s = p
  obtain ⟨res, s'⟩ := p
  cases res with
  | ok a => exact fun h => ⟨fun q hq => (by cases hq), fun hi => h hi⟩
  | error e => exact fun h => ⟨fun q hq => (by cases hq; exact h.2 q rfl), fun hi => h.1 hi⟩

end Effects

end Core
