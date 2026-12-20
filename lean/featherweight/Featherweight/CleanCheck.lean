/-
Featherweight Brava — T5's premise, decided (finding #475).

`Deloan.Clean` is a `Prop`: the syntactic premises of T5 (`Core.Deloan.t5`).
`cleanB` computes it, and `cleanB_sound` shows that `cleanB p = true` gives
`Clean p`, so a program `cleanB` accepts is one T5 covers. `featherweight run`
prints the verdict for a translated Brava program, and
`verification/tools/core_sweep.py` fails on any translated fixture that is
not clean: the claim that translated Brava satisfies the premises is checked
on the corpus, not assumed.

`cleanWhy` names the first premise that fails, for the report.
-/
import Featherweight.Deloan

namespace Core
namespace Deloan

def nameOKB (x : String) : Bool :=
  decide ('#' ∉ x.toList) && decide ('\'' ∉ x.toList) && x != "result"

theorem nameOKB_sound {x : String} (h : nameOKB x = true) : NameOK x := by
  simp only [nameOKB, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

def loanTyB (t : Ty) : Bool := !t.hasPosition && !t.hasHandle

theorem loanTyB_sound {t : Ty} (h : loanTyB t = true) : LoanTy t := by
  simp only [loanTyB, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨h.1, h.2⟩

/-- A name that is not a parameter of `fn`. -/
def notParam (fn : Fn) (x : String) : Bool := decide (x ∉ fn.params.map (·.name))

theorem notParam_sound {fn : Fn} {x : String} (h : notParam fn x = true) :
    x ∉ fn.params.map (·.name) := by
  simpa only [notParam, decide_eq_true_eq] using h

def notLoaned (p : Program) (x : String) : Bool := decide (x ∉ loanedNames p)

theorem notLoaned_sound {p : Program} {x : String} (h : notLoaned p x = true) :
    x ∉ loanedNames p := by
  simpa only [notLoaned, decide_eq_true_eq] using h

/-- A binder a `case` arm may introduce. -/
def binderOKB (fn : Fn) (pt : Pat) : Bool :=
  match Pat.binder pt with
  | some x => nameOKB x && notParam fn x
  | none => true

def okSB (p : Program) (fn : Fn) : Stmt → Bool
  | .decl x t _ => nameOKB x && notParam fn x && (notLoaned p x || loanTyB t)
  | .with h _ _ _ => nameOKB h && notParam fn h && notLoaned p h && (muts fn).all (·.ty.inert) &&
      (muts fn).all (·.ty.relFree p)
  | .move d src => nameOKB d && notParam fn d && notLoaned p d && notParam fn src
  | .case _ arms => arms.all fun a => binderOKB fn a.1
  | .try _ hs => hs.all fun h => nameOKB h.2.1 && notParam fn h.2.1
  | .withMatch src x _ error _ => nameOKB x && notParam fn x && notLoaned p x &&
      (muts fn).all (·.ty.inert) && (muts fn).all (·.ty.relFree p) &&
      notParam fn src && notLoaned p src &&
      error.all (fun name => nameOKB name && notParam fn name)
  | .mapTake x _ _ _ => nameOKB x && notParam fn x && notLoaned p x && (muts fn).all (·.ty.inert) &&
      (muts fn).all (·.ty.relFree p)
  | .mapPut m _ x => notLoaned p m && (notParam fn m || keeps fn) && notParam fn x
  | .mapMerge a b _ => notLoaned p a && notParam fn a && notLoaned p b && notParam fn b
  | .loanCall f args => !decide (f ∈ keepNames p) || (loansOf args).all fun x => decide (x ∉ (muts fn).map (·.name))
  | _ => true

theorem okSB_sound {p : Program} {fn : Fn} (s : Stmt) (h : okSB p fn s = true) : OkS p fn s := by
  cases s with
  | decl x t e =>
      simp only [okSB, Bool.and_eq_true, Bool.or_eq_true] at h
      obtain ⟨⟨hn, hp⟩, hl⟩ := h
      refine ⟨nameOKB_sound hn, notParam_sound hp, fun hx => ?_⟩
      rcases hl with hl | hl
      · exact absurd hx (notLoaned_sound hl)
      · exact loanTyB_sound hl
  | «with» h0 t e b =>
      simp only [okSB, Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨hn, hp⟩, hl⟩, hm⟩, hr⟩ := h
      exact ⟨nameOKB_sound hn, notParam_sound hp, notLoaned_sound hl, List.all_eq_true.mp hm,
        List.all_eq_true.mp hr⟩
  | move d src =>
      simp only [okSB, Bool.and_eq_true] at h
      obtain ⟨⟨⟨hn, hp⟩, hl⟩, hs⟩ := h
      exact ⟨nameOKB_sound hn, notParam_sound hp, notLoaned_sound hl, notParam_sound hs⟩
  | case scr arms =>
      simp only [okSB, List.all_eq_true] at h
      intro a ha x hx
      have := h a ha
      simp only [binderOKB, hx, Bool.and_eq_true] at this
      exact ⟨nameOKB_sound this.1, notParam_sound this.2⟩
  | «try» b hs =>
      simp only [okSB, List.all_eq_true, Bool.and_eq_true] at h
      intro x hx
      exact ⟨nameOKB_sound (h x hx).1, notParam_sound (h x hx).2⟩
  | withMatch src x _ error _ =>
      simp only [okSB, Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨hn, hp⟩, hl⟩, hm⟩, hr⟩, sp⟩, sl⟩, he⟩ := h
      refine ⟨nameOKB_sound hn, notParam_sound hp, notLoaned_sound hl, List.all_eq_true.mp hm,
        List.all_eq_true.mp hr, notParam_sound sp, notLoaned_sound sl, ?_⟩
      intro name heq
      subst heq
      simp only [Option.all_some, Bool.and_eq_true] at he
      exact ⟨nameOKB_sound he.1, notParam_sound he.2⟩
  | mapTake x _ _ _ =>
      simp only [okSB, Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨hn, hp⟩, hl⟩, hm⟩, hr⟩ := h
      exact ⟨nameOKB_sound hn, notParam_sound hp, notLoaned_sound hl, List.all_eq_true.mp hm,
        List.all_eq_true.mp hr⟩
  | mapPut m _ x =>
      simp only [okSB, Bool.and_eq_true, Bool.or_eq_true] at h
      obtain ⟨⟨hl, hp⟩, hx⟩ := h
      exact ⟨notLoaned_sound hl, hp.imp notParam_sound id, notParam_sound hx⟩
  | mapMerge a b _ =>
      simp only [okSB, Bool.and_eq_true] at h
      obtain ⟨⟨⟨hal, hap⟩, hbl⟩, hbp⟩ := h
      exact ⟨notLoaned_sound hal, notParam_sound hap, notLoaned_sound hbl, notParam_sound hbp⟩
  | loanCall f args =>
      simp only [okSB, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.all_eq_true,
        decide_eq_true_eq] at h
      intro hk x hx
      rcases h with h | h
      · exact absurd hk h
      · exact h x hx
  | _ => trivial

/-- A parameter: a lent one of a `LoanTy` type; a `mutable` one of a `LoanTy` type or, in a function
whose loans are kept (`keeps`, #811), a handle carrier no copied-back loan lends. -/
def paramOKB (p : Program) (fn : Fn) (q : Param) : Bool :=
  nameOKB q.name && (notLoaned p q.name || loanTyB q.ty) &&
    (!q.isMutable || loanTyB q.ty || (keeps fn && notLoaned p q.name))

def relFnB (p : Program) (fn : Fn) : Bool :=
  match fn.releases with
  | some r => decide ('#' ∉ r.toList) && fn.params.all fun q => notLoaned p q.name && !q.isMutable
  | none => true

theorem relFnB_sound {p : Program} {fn : Fn} (h : relFnB p fn = true) : RelFnClean p fn := by
  intro r hr
  simp only [relFnB, hr, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true'] at h
  exact ⟨h.1, fun q hq => ⟨notLoaned_sound (h.2 q hq).1, (h.2 q hq).2⟩⟩

def okFnB (p : Program) (fn : Fn) : Bool :=
  decide ('#' ∉ fn.name.toList) &&
  fn.params.all (paramOKB p fn) &&
  decide (fn.params.map (·.name)).Nodup &&
  (flattenBlock fn.body).all (okSB p fn) &&
  relFnB p fn

theorem okFnB_sound {p : Program} {fn : Fn} (h : okFnB p fn = true) : OkFn p fn := by
  simp only [okFnB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hname, hps⟩, hnd⟩, hss⟩, hrel⟩ := h
  refine ⟨hname, fun q hq => ?_, hnd, fun s hs => okSB_sound s (hss s hs), relFnB_sound hrel⟩
  have := hps q hq
  simp only [paramOKB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at this
  obtain ⟨⟨hn, hl⟩, hm⟩ := this
  refine ⟨nameOKB_sound hn, fun hx => ?_, fun hmut => ?_⟩
  · rcases hl with hl | hl
    · exact absurd hx (notLoaned_sound hl)
    · exact loanTyB_sound hl
  · rcases hm with (hm | hm) | hm
    · rw [hmut] at hm; cases hm
    · exact .inl (loanTyB_sound hm)
    · exact .inr ⟨hm.1, notLoaned_sound hm.2⟩

/-- **T5's premise, decided.** -/
def cleanB (p : Program) : Bool := p.fns.all (okFnB p)

theorem cleanB_sound {p : Program} (h : cleanB p = true) : Clean p := by
  simp only [cleanB, List.all_eq_true] at h
  exact fun fn hfn => okFnB_sound (h fn hfn)

/-- Which premise fails first, for `featherweight run`. -/
def cleanWhy (p : Program) : Option String := do
  for fn in p.fns do
    if '#' ∈ fn.name.toList then
      return s!"function {fn.name}: its name contains '#'"
    for q in fn.params do
      unless paramOKB p fn q do
        return s!"function {fn.name}: parameter {q.name} (a reserved name, a lent parameter of a type with a handle or a position, or a `mutable` one of such a type that is not a handle carrier of a kept-loan function, or that a copied-back loan lends)"
    unless decide (fn.params.map (·.name)).Nodup do
      return s!"function {fn.name}: two parameters share a name"
    for s in flattenBlock fn.body do
      unless okSB p fn s do
        return s!"function {fn.name}: statement {repr s} (a reserved or parameter name bound, a kept loan lending a parameter its loan copy returns, or a lent variable of a type with a handle at the top or a position, or a `with` beside a `mutable` parameter whose type holds a handle or a record with a `release` function, or is a function type in a program declaring a `release` function)"
    unless relFnB p fn do
      return s!"function {fn.name}: a release function of a reserved record name, or with a lent or `mutable` parameter"
  none

end Deloan
end Core
