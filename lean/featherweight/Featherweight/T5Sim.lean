/-
Featherweight Brava — T5: relational rules for the two programs.

`KX w` relates expressions (frames by `EnvX w`), `KS p F L` statements of `F`'s
frame (frames by `EnvRev`, the rewritten frame satisfying `Inv`). `Sim2 K1 K2`
starts related by `K1` and ends related by `K2`: a call's body runs under `KS`, its
`ensure` (which sees `result`) under `KX`.
-/
import Featherweight.T5NC

namespace Core
namespace Deloan

open Core.Proof

/-! ## Two relations -/

def Sim2 (K1 K2 : RelK) (R : α → β → Prop) (x : M α) (y : M β) : Prop :=
  ∀ s0 s, K1.S s0 s → SimAt K2 R s0 s x y

theorem Sim2.ofSim {K : RelK} {R : α → β → Prop} {x : M α} {y : M β} (h : Sim K R x y) : Sim2 K K R x y := h

theorem Sim2.bindTo {K1 K2 : RelK} {x : M α} {y : M β} {f : α → M γ} {g : β → M δ} {R : α → β → Prop}
    {R' : γ → δ → Prop} (hx : Sim K1 R x y) (hf : ∀ a b, R a b → Sim2 K1 K2 R' (f a) (g b))
    (hE : ∀ e e' t0 t, K1.G e → K1.E e e' t0 t → K1.S t0 t → K2.G e ∧ K2.E e e' t0 t ∧ K2.S t0 t)
    (hG : ∀ e, K2.G e → K1.G e) : Sim2 K1 K2 R' (x >>= f) (y >>= g) := by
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
      obtain ⟨hr, hs1⟩ := h (hG e hg)
      cases r' with
      | ok _ => exact hr.elim
      | error e' => exact ⟨(hE e e' s1 t1 (hG e hg) hr hs1).2.1, (hE e e' s1 t1 (hG e hg) hr hs1).2.2⟩

theorem Sim2.weaken {K1 K2 : RelK} {x : M α} {y : M β} {R : α → β → Prop} (h : Sim K2 R x y)
    (hS : ∀ s0 s, K1.S s0 s → K2.S s0 s) : Sim2 K1 K2 R x y := fun s0 s hs => h s0 s (hS s0 s hs)

/-! ## Expressions -/

section prog
variable (p : Program) (o : Oracle)

/-- The two contexts. -/
abbrev cx0 : Ctx := ⟨p, o⟩
abbrev cx1 : Ctx := ⟨deloan p, o⟩

end prog

/-- The rewritten expression: `substR` in a loan copy's `ensure`, else itself. -/
def sub : Bool → Expr → Expr
  | false, e => e
  | true, e => substR e

def subs : Bool → List Expr → List Expr
  | false, es => es
  | true, es => substRs es

def subf : Bool → List (String × Expr) → List (String × Expr)
  | false, fs => fs
  | true, fs => substRf fs

theorem readVar_run (x : String) (s : St) : (ExceptT.run (readVar x)).run s =
    ((match s.env.lookup x with
      | some ⟨_, some v⟩ => .ok v
      | some ⟨_, none⟩ => .error (.stuck s!"read of dead binding {x} (moved, released or loaned across a panic)")
      | none => .error (.stuck s!"unbound name {x}")), s) := by
  unfold readVar lookup
  simp only [run_bind_eq]
  have : (ExceptT.run (get : M St)).run s = (.ok s, s) := rfl
  rw [this]
  dsimp only
  rcases s.env.lookup x with _ | ⟨t, _ | v⟩ <;> rfl

theorem readVar_good {x : String} {s : St} (h : GoodR Good5 ((ExceptT.run (readVar x)).run s).1) :
    ∃ b v, s.env.lookup x = some b ∧ b.val = some v ∧ (ExceptT.run (readVar x)).run s = (.ok v, s) := by
  rw [readVar_run] at h ⊢
  revert h
  rcases hl : s.env.lookup x with _ | ⟨t, _ | v⟩
  · exact fun h => h.elim
  · exact fun h => h.elim
  · exact fun _ => ⟨_, v, rfl, rfl, rfl⟩

section X
variable {LN : List String} {w : Bool}

abbrev SX (LN : List String) (w : Bool) (x y : M α) : Prop := Sim (KX LN w) (fun a b : α => a = b) x y

theorem KX_E {LN : List String} {w : Bool} {e e' : Signal} {t0 t : St} : (KX LN w).E e e' t0 t ↔ e = e' := Iff.rfl

theorem resRX_refl {LN : List String} {w : Bool} {t0 t : St} (r : Except Signal α) :
    ResR (fun a b : α => a = b) (fun e e' => (KX LN w).E e e' t0 t) r r := by
  cases r <;> simp only [ResR, KX_E]

namespace SX

theorem pure' (a : α) : SX LN w (pure a : M α) (pure a) := Sim.pure' rfl
theorem throw' (e : Signal) : SX LN w (throw e : M α) (throw e) := Sim.throw' fun _ _ _ _ => KX_E.mpr rfl
theorem stuck' (m : String) : SX LN w (stuck m : M α) (stuck m) := throw' _
theorem raise' (g : Catalogue) : SX LN w (raise g : M α) (raise g) := throw' _

theorem bind' {x y : M α} {f g : α → M β} (hx : SX LN w x y) (hf : ∀ a, SX LN w (f a) (g a)) :
    SX LN w (x >>= f) (y >>= g) := Sim.bind' hx fun a _ h => h ▸ hf a

theorem map' {x y : M α} {f : α → β} (hx : SX LN w x y) : SX LN w (f <$> x) (f <$> y) := by
  simp only [← bind_pure_comp]; exact bind' hx fun _ => pure' _

theorem mapM' {l : List α} {f g : α → M β} (hf : ∀ a ∈ l, SX LN w (f a) (g a)) :
    SX LN w (l.mapM f) (l.mapM g) := Sim.mapM' hf

theorem forIn' {l : List α} {f g : α → PUnit → M (ForInStep PUnit)} (hf : ∀ a ∈ l, SX LN w (f a ⟨⟩) (g a ⟨⟩)) :
    SX LN w (forIn l ⟨⟩ f) (forIn l ⟨⟩ g) := Sim.forIn' hf

theorem liftExcept' (r : Except Signal α) : SX LN w (liftExcept r) (liftExcept r) :=
  Sim.liftExcept' fun _ _ _ _ => resRX_refl r

theorem envFree {x : M α} (hx : EnvFree x) : SX LN w x x := by
  intro s0 s ⟨hsame, henv⟩ _
  have h0 := hx s0 s0.env
  have h1 := hx s0 s.env
  simp only [] at h0
  rw [show ({ s0 with env := s0.env } : St) = s0 from rfl] at h0
  rw [hsame, h1]
  revert h0
  generalize (ExceptT.run x).run s0 = q
  obtain ⟨r, t⟩ := q
  intro h0
  have ht : t.env = s0.env := congrArg (fun q => q.2.env) h0
  refine ⟨resRX_refl r, rfl, ?_⟩
  show EnvX LN w t.env s.env
  rw [ht]; exact henv

theorem readVar' (x : String) (hw : w = true → x ≠ "result") : SX LN w (readVar x) (readVar x) := by
  intro s0 s ⟨hsame, henv⟩ hg
  obtain ⟨b0, v, hl, hv, hr⟩ := readVar_good hg
  have hl' : ∃ b, s.env.lookup x = some b ∧ b.val = some v := by
    cases w with
    | false => obtain ⟨b, h1, h2, _⟩ := EnvRev.val henv hl hv; exact ⟨b, h1, h2⟩
    | true =>
        obtain ⟨e0', e', rv, he, hrev, _, hcase⟩ := henv
        have hx := hw rfl
        have hxr : (x == "result") = false := by simpa using hx
        have hl0 : e0'.lookup x = some b0 := by
          rcases hcase with ⟨he0, _⟩ | ⟨v', he0, _⟩
          · rw [← he0]; exact hl
          · rw [he0] at hl; simpa [List.lookup_cons, hxr] using hl
        obtain ⟨b, h1, h2, _⟩ := EnvRev.val hrev hl0 hv
        exact ⟨b, by rw [he]; simpa [List.lookup_cons, hxr] using h1, h2⟩
  obtain ⟨b, h1, h2⟩ := hl'
  rw [hr, readVar_run, h1]
  obtain ⟨bt, bv⟩ := b
  simp only at h2
  subst h2
  exact ⟨rfl, hsame, henv⟩

end SX
end X

/-! ## The functions of the rewritten program -/

theorem notHash_lname (fn : Fn) (h : '#' ∉ fn.name.toList) (f : String) : (fn.name == lname f) = false := by
  have : fn.name ≠ lname f := by
    intro he
    apply h
    rw [he, lname]
    simp [String.toList_append]
  simpa using this

theorem lname_inj {f g : String} : lname f = lname g ↔ f = g := by
  unfold lname
  constructor
  · intro h
    have := congrArg String.toList h
    simp only [String.toList_append, List.cons_append, List.nil_append, List.cons.injEq, true_and] at this
    exact String.toList_inj.mp (by simpa using this)
  · intro h; rw [h]

theorem find_plain (p : Program) (hc : Clean p) (f : String) :
    (deloan p).fns.find? (·.name == f) = (p.fns.find? (·.name == f)).map (plainFn (keepNames p)) ∨
      p.fns.find? (·.name == f) = none := by
  unfold deloan
  simp only [List.find?_append, List.find?_map]
  cases h : p.fns.find? (·.name == f) with
  | none => exact .inr rfl
  | some fn =>
      left
      have : List.find? ((fun x => x.name == f) ∘ plainFn (keepNames p)) p.fns = some fn := by
        rw [show ((fun x : Fn => x.name == f) ∘ plainFn (keepNames p)) = (·.name == f) from rfl]; exact h
      simp [this]

theorem find_loan (p : Program) (hc : Clean p) (f : String) :
    (deloan p).fns.find? (·.name == lname f) = (p.fns.find? (·.name == f)).map (loanFn (keepNames p)) := by
  unfold deloan
  simp only [List.find?_append, List.find?_map]
  have h1 : List.find? ((fun x => x.name == lname f) ∘ plainFn (keepNames p)) p.fns = none := by
    rw [List.find?_eq_none]
    intro fn hfn
    simpa [plainFn] using notHash_lname fn (hc fn hfn).1 f
  have h2 : ((fun x : Fn => x.name == lname f) ∘ loanFn (keepNames p)) = (·.name == f) := by
    funext fn
    show (lname fn.name == lname f) = (fn.name == f)
    by_cases h : fn.name = f
    · simp [h]
    · have : lname fn.name ≠ lname f := fun he => h (lname_inj.mp he)
      rw [beq_false_of_ne this, beq_false_of_ne h]
  rw [h1, h2]
  rfl

end Deloan
end Core
