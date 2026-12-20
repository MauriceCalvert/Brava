/-
Featherweight Brava — a relational domain for the proof layer (finding #701).

The interval analysis of `Proof` knows each binding on its own. A `require
a.ns + b.ns <= SPAN` then says nothing of the body's `a.ns + b.ns` (the
interval of the sum is the sum of the intervals), and a parser's `i <= j`
says nothing of `j - i`. This file defines the relational facts that close
those gaps and proves them sound:

* a *linear form* (`Lin`): a constant plus integer multiples of *atoms*, an
  atom being a variable, a field path of one (`a.ns`) or the length of a
  variable's collection (`count(xs)`, path `[countF]`, finding #756); `linOf`
  reads one off an integer expression built from literals, atoms, `+`, `-`,
  unary `-` and multiplication by a literal on either side;
* a *fact* is a linear form `f` known to satisfy `f ≤ 0`. `factsOf` collects
  facts from a condition assumed true (`l <= r`, `l < r`, `l == r`, `and`,
  `not` of a comparison): the shapes of a `require`, an `if` / `while`
  condition, an invariant; `assignFacts` gives those of `x = e` (`x - e ≤ 0`
  and `e - x ≤ 0`) after `kill` drops every fact that mentions `x`;
* `upper facts box t` is an upper bound of the form `t`: the least of its
  bound from the atoms' intervals alone (`upperI`), and, for each fact and
  each sum of two facts `f` (difference chains `i ≤ j`, `j ≤ n`), the bound
  of the residual `t - f` (`t ≤ (t - f) + f ≤ (t - f)`). The residual is
  normalised (`norm`: one term per atom, zero terms dropped), so a fact over
  exactly the target's atoms leaves a constant. `lower` is `-upper (-t)`.

Soundness (`upper_sound`, `lower_sound`): under any valuation of the atoms
that satisfies the facts and lies in their intervals, the form's value lies
within the bounds. `factsOf_sound` and `assign_sound` show the collected facts
hold: a condition that holds yields facts that hold, and after an assignment
the kept facts and the new equalities hold for the updated valuation.

The facts are stated over a reference semantics of the linear fragment
(`ival`: atoms read from a valuation, exact integer arithmetic, as `evalPrim`
computes on `.int`). What this file does not do is thread the facts through
`astmt` and `T7`: the abstract state `AState` holds one abstract value per
binding, and `Covers` (on which every statement proof of `StmtProof`,
`StmtCases`, `CallProof` rests) is unary. Consulting the facts in `bindTo`
needs a second component of the state and a `Covers` conjunct that every
statement proof preserves; that is the open part of #701 (rationale 27 §8).
-/
import Featherweight.Sound

namespace Core.Proof.RelDom

open Core Core.Proof

/-! ## Atoms and linear forms -/


-- `Terms`, `Lin` and `Facts` are defined in `Proof` (the fact component of `AFState`).

def sumT (ρ : Atom → Int) : Terms → Int
  | [] => 0
  | (x, k) :: ts => k * ρ x + sumT ρ ts

namespace Lin

def eval (ρ : Atom → Int) (l : Lin) : Int := l.c + sumT ρ l.ts


end Lin

theorem sumT_append (ρ : Atom → Int) : ∀ a b : Terms, sumT ρ (a ++ b) = sumT ρ a + sumT ρ b
  | [], b => by simp [sumT]
  | (x, k) :: a, b => by simp [sumT, sumT_append ρ a b]; omega

theorem sumT_scale (ρ : Atom → Int) (k : Int) :
    ∀ ts : Terms, sumT ρ (ts.map fun p => (p.1, k * p.2)) = k * sumT ρ ts
  | [] => by simp [sumT]
  | (x, j) :: ts => by
      simp only [List.map_cons, sumT, sumT_scale ρ k ts, Int.mul_add, Int.mul_assoc]

namespace Lin

theorem eval_const (ρ : Atom → Int) (n : Int) : (const n).eval ρ = n := by simp [eval, const, sumT]
theorem eval_atom (ρ : Atom → Int) (x : Atom) : (atom x).eval ρ = ρ x := by simp [eval, atom, sumT]
theorem eval_add (ρ : Atom → Int) (a b : Lin) : (a.add b).eval ρ = a.eval ρ + b.eval ρ := by
  simp [eval, add, sumT_append]; omega
theorem eval_scale (ρ : Atom → Int) (k : Int) (a : Lin) : (a.scale k).eval ρ = k * a.eval ρ := by
  simp [eval, scale, sumT_scale, Int.mul_add]
theorem eval_sub (ρ : Atom → Int) (a b : Lin) : (a.sub b).eval ρ = a.eval ρ - b.eval ρ := by
  simp [sub, eval_add, eval_scale]; omega

end Lin


/-- The reference semantics of the linear fragment: atoms read from `ρ`, exact
integer arithmetic (what `evalPrim` computes on `.int` operands). -/
def ival (ρ : Atom → Int) : Expr → Option Int
  | .val (.int n) => some n
  | .prim .add [a, b] => do pure ((← ival ρ a) + (← ival ρ b))
  | .prim .sub [a, b] => do pure ((← ival ρ a) - (← ival ρ b))
  | .prim .neg [a] => do pure (-(← ival ρ a))
  | .prim .mul [.val (.int k), a] => do pure (k * (← ival ρ a))
  | .prim .mul [a, .val (.int k)] => do pure ((← ival ρ a) * k)
  | .var x => some (ρ (x, []))
  | .field e f => (atomOf (.field e f)).map ρ
  | .prim .count [e] => (atomOf (.prim .count [e])).map ρ
  | .prim .ipow [.val (.int 2), e] => (atomOf (.prim .ipow [.val (.int 2), e])).map ρ
  | .call f args => (args.mapM argV).map fun ys => ρ (f, callF :: ys)
  | .prim .mul [a, b] => match atomOf a, atomOf b with
    | some x, some y => some (ρ (mulA x y))
    | _, _ => none
  -- proof mode (finding #910): an opaque term that is its operand
  | .opaque ty [a] _ _ _ conv scale inl _ => if opaqueSees ty conv scale inl then ival ρ a else none
  | _ => none

theorem ival_mul (ρ : Atom → Int) {a b : Expr} {x y : Atom} (ha : atomOf a = some x)
    (hb : atomOf b = some y) : ival ρ (.prim .mul [a, b]) = some (ρ (mulA x y)) := by
  rw [ival.eq_12 ρ a b (fun k e => by subst e; simp [atomOf] at ha)
    (fun k e => by subst e; simp [atomOf] at hb)]
  simp [ha, hb]

theorem linOf_sound (p : Program) (ρ : Atom → Int) (e : Expr) : ∀ l : Lin, linOf p e = some l → ival ρ e = some (l.eval ρ) := by
  fun_induction linOf p e with
  | case1 n => intro l h; simp at h; subst h; simp [ival, Lin.eval_const]
  | case2 a b iha ihb | case3 a b iha ihb =>
      intro l h
      simp only [bind, Option.bind] at h
      cases ha : linOf p a <;> cases hb : linOf p b <;> simp_all [pure] <;> subst h <;>
        simp [ival, iha, ihb, Lin.eval_add, Lin.eval_sub, bind, Option.bind, pure]
  | case4 a iha | case5 k a iha =>
      intro l h
      simp only [bind, Option.bind] at h
      cases ha : linOf p a <;> simp_all [pure] <;> subst h <;>
        simp [ival, iha, Lin.eval_scale, bind, Option.bind, pure]
  | case6 a k hne iha =>
      intro l h
      simp only [bind, Option.bind] at h
      cases ha : linOf p a with
      | none => simp [ha] at h
      | some la =>
        simp only [ha, pure, Option.some.injEq] at h
        subst h
        have hv : ival ρ (.prim .mul [a, .val (.int k)]) = (ival ρ a).map (· * k) := by
          rw [ival.eq_6 ρ a k hne]; cases ival ρ a <;> rfl
        rw [hv, iha la ha, Lin.eval_scale]
        simp [Int.mul_comm]
  | case7 x => intro l h; simp at h; subst h; simp [ival, Lin.eval_atom]
  | case8 e f =>
      intro l h
      cases hx : atomOf (.field e f) with
      | none => simp [hx] at h
      | some x => simp [hx] at h; subst h; simp [ival, hx, Lin.eval_atom]
  | case9 e =>
      intro l h
      cases hx : atomOf (.prim .count [e]) with
      | none => simp [hx] at h
      | some x => simp [hx] at h; subst h; simp [ival, hx, Lin.eval_atom]
  | case10 e =>
      intro l h
      cases hx : atomOf (.prim .ipow [.val (.int 2), e]) with
      | none => simp [hx] at h
      | some x => simp [hx] at h; subst h; simp [ival, hx, Lin.eval_atom]
  | case11 f args =>
      intro l h
      unfold callAtom at h
      split at h
      · cases hy : args.mapM argV with
        | none => simp [hy] at h
        | some ys => simp [hy] at h; subst h; simp [ival, hy, Lin.eval_atom]
      · simp at h
  | case12 => intro l h; simp at h
  | case13 a b h1 h2 x y hb ha hk => intro l h; cases h; rw [ival_mul ρ ha hb, Lin.eval_atom]
  | case14 | case15 => intro l h; simp_all [ival]
  | case16 => intro l h; simp at h
  | case17 => intro l h; simp at h


/-! ## The normal form: one term per atom, no zero terms -/


theorem sumT_addTerm (ρ : Atom → Int) (x : Atom) (k : Int) :
    ∀ ts, sumT ρ (addTerm x k ts) = k * ρ x + sumT ρ ts
  | [] => by simp [addTerm, sumT]
  | (y, j) :: ts => by
      by_cases h : y = x
      · subst h; simp [addTerm, sumT, Int.add_mul]; omega
      · have hb : (y == x) = false := by simpa using h
        rw [show addTerm x k ((y, j) :: ts) = (y, j) :: addTerm x k ts by simp [addTerm, hb]]
        simp only [sumT]; rw [sumT_addTerm ρ x k ts]; omega


theorem sumT_normT (ρ : Atom → Int) : ∀ ts, sumT ρ (normT ts) = sumT ρ ts
  | [] => rfl
  | (x, k) :: ts => by simp [normT, sumT_addTerm, sumT, sumT_normT ρ ts]


theorem sumT_dropZero (ρ : Atom → Int) : ∀ ts, sumT ρ (dropZero ts) = sumT ρ ts
  | [] => rfl
  | (x, k) :: ts => by
      have ih := sumT_dropZero ρ ts
      by_cases h : k = 0
      · subst h; simp [dropZero, List.filter, sumT] at *; exact ih
      · have hk : (k != 0) = true := by simpa using h
        simp only [dropZero, List.filter, hk, sumT] at *; omega


theorem Lin.eval_norm (ρ : Atom → Int) (l : Lin) : l.norm.eval ρ = l.eval ρ := by
  simp [Lin.norm, Lin.eval, sumT_dropZero, sumT_normT]

/-! ## Bounds from the atoms' intervals -/


def BoxOK (box : Box) (ρ : Atom → Int) : Prop := ∀ x, (box x).mem (ρ x)


theorem termHi_sound {box : Box} {ρ : Atom → Int} (hb : BoxOK box ρ) {x : Atom} {k u : Int}
    (h : termHi box x k = some u) : k * ρ x ≤ u := by
  obtain ⟨hl, hh⟩ := hb x
  unfold termHi at h
  split at h
  · cases e : (box x).hi with
    | none => simp [e] at h
    | some v => simp [e] at h; subst h; exact Int.mul_le_mul_of_nonneg_left (hh v e) (by assumption)
  · cases e : (box x).lo with
    | none => simp [e] at h
    | some v => simp [e] at h; subst h; exact Int.mul_le_mul_of_nonpos_left (by omega) (hl v e)


theorem sumHi_sound {box : Box} {ρ : Atom → Int} (hb : BoxOK box ρ) :
    ∀ (ts : Terms) (u : Int), sumHi box ts = some u → sumT ρ ts ≤ u
  | [], u, h => by simp [sumHi] at h; subst h; simp [sumT]
  | (x, k) :: ts, u, h => by
      simp only [sumHi, bind, Option.bind, pure] at h
      cases h1 : termHi box x k <;> cases h2 : sumHi box ts <;> simp_all
      have := termHi_sound hb h1
      have := sumHi_sound hb ts _ h2
      simp [sumT]; omega


theorem upperI_sound {box : Box} {ρ : Atom → Int} (hb : BoxOK box ρ) {l : Lin} {u : Int}
    (h : upperI box l = some u) : l.eval ρ ≤ u := by
  unfold upperI at h
  cases e : sumHi box l.norm.ts with
  | none => simp [e] at h
  | some v =>
      simp [e] at h; subst h
      have := sumHi_sound hb _ _ e
      rw [← Lin.eval_norm]; simp [Lin.eval, Lin.norm] at this ⊢; omega

/-! ## Facts -/

def Holds (ρ : Atom → Int) (fs : Facts) : Prop := ∀ f ∈ fs, f.eval ρ ≤ 0


theorem sumT_div (ρ : Atom → Int) (d : Int) : ∀ ts : Terms, ts.all (fun p => p.2 % d == 0) = true →
    sumT ρ ts = d * sumT ρ (ts.map (fun p => (p.1, p.2 / d)))
  | [], _ => by simp [sumT]
  | (x, k) :: ts, h => by
      simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
      simp only [List.map_cons, sumT]
      rw [sumT_div ρ d ts h.2, Int.mul_add, ← Int.mul_assoc, Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h.1)]

/-- A tightened fact holds where the fact does (finding #909). -/
theorem tighten_sound {ρ : Atom → Int} {f g : Lin} (ht : tighten f = some g) (hf : f.eval ρ ≤ 0) :
    g.eval ρ ≤ 0 := by
  unfold tighten at ht
  split at ht
  · cases ht
  · rename_i x k rest heq
    split at ht
    · rename_i hc
      cases ht
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨hd, hall⟩ := hc
      have hd' : (0 : Int) < (k.natAbs : Int) := by omega
      rw [← Lin.eval_norm] at hf
      simp only [Lin.eval] at hf ⊢
      rw [sumT_div ρ _ _ hall] at hf
      have : sumT ρ (f.norm.ts.map (fun p => (p.1, p.2 / (k.natAbs : Int)))) ≤ (-f.norm.c) / (k.natAbs : Int) := by
        rw [Int.le_ediv_iff_mul_le hd', Int.mul_comm]; omega
      omega
    · cases ht

theorem combos_sound {ρ : Atom → Int} {fs : Facts} (h : Holds ρ fs) : ∀ g ∈ combos fs, g.eval ρ ≤ 0 := by
  have base : ∀ g ∈ fs ++ fs.flatMap (fun f => fs.map fun g => f.add g), g.eval ρ ≤ 0 := by
    intro g hg
    simp only [List.mem_append, List.mem_flatMap, List.mem_map] at hg
    rcases hg with hg | ⟨f, hf, g', hg', rfl⟩
    · exact h g hg
    · have := h f hf; have := h g' hg'; rw [Lin.eval_add]; omega
  intro g hg
  simp only [combos, List.mem_append, List.mem_filterMap] at hg
  rcases hg with hg | ⟨f, hf, ht⟩
  · exact base g (List.mem_append.mpr hg)
  · exact tighten_sound ht (base f (List.mem_append.mpr hf))


theorem minOpt_sound {P : Int → Prop} {a b : Option Int} (ha : ∀ u, a = some u → P u)
    (hb : ∀ u, b = some u → P u) : ∀ u, minOpt a b = some u → P u := by
  intro u h
  cases a <;> cases b <;> simp [minOpt] at h <;> subst h
  · exact hb _ rfl
  · exact ha _ rfl
  · rename_i a b
    rcases Int.le_total a b with hab | hab
    · rw [Int.min_eq_left hab]; exact ha _ rfl
    · rw [Int.min_eq_right hab]; exact hb _ rfl


theorem foldl_min_sound {P : Int → Prop} {L : List Lin} (g : Lin → Option Int)
    (hg : ∀ f ∈ L, ∀ u, g f = some u → P u) :
    ∀ (L' : List Lin), (∀ f ∈ L', f ∈ L) → ∀ acc : Option Int, (∀ u, acc = some u → P u) →
      ∀ u, L'.foldl (fun acc f => minOpt acc (g f)) acc = some u → P u
  | [], _, acc, ha => ha
  | f :: L', hs, acc, ha => by
      simp only [List.foldl_cons]
      exact foldl_min_sound g hg L' (fun x hx => hs x (List.mem_cons_of_mem _ hx)) _
        (minOpt_sound ha (hg f (hs f (List.mem_cons_self ..))))

theorem upper_sound {fs : Facts} {box : Box} {ρ : Atom → Int} (hf : Holds ρ fs) (hb : BoxOK box ρ)
    {t : Lin} {u : Int} (h : upper fs box t = some u) : t.eval ρ ≤ u := by
  refine foldl_min_sound (L := combos fs) (P := fun u => t.eval ρ ≤ u) (fun f => upperI box (t.sub f)) ?_
    (combos fs) (fun _ h => h) _ (fun u h => upperI_sound hb h) u h
  intro f hm u hu
  have h1 := upperI_sound hb hu
  have h2 := combos_sound hf f hm
  rw [Lin.eval_sub] at h1; omega


theorem lower_sound {fs : Facts} {box : Box} {ρ : Atom → Int} (hf : Holds ρ fs) (hb : BoxOK box ρ)
    {t : Lin} {v : Int} (h : lower fs box t = some v) : v ≤ t.eval ρ := by
  unfold lower at h
  cases e : upper fs box (t.scale (-1)) with
  | none => simp [e] at h
  | some w =>
      simp [e] at h; subst h
      have := upper_sound hf hb e
      rw [Lin.eval_scale] at this; omega


/-- Facts that hold of a valuation in the box are never found infeasible. -/
theorem infeasible_sound {fs : Facts} {box : Box} {ρ : Atom → Int} (hf : Holds ρ fs) (hb : BoxOK box ρ) :
    infeasible fs box = false := by
  unfold infeasible
  rw [List.any_eq_false]
  intro g hg
  cases hu : upperI box (g.scale (-1)) with
  | none => simp
  | some u =>
      have h1 := upperI_sound hb hu
      have h2 := combos_sound hf g hg
      rw [Lin.eval_scale] at h1
      simp only [decide_eq_true_eq]
      omega

theorem elimPair_sound {ρ : Atom → Int} {d f g : Lin} (h : elimPair d f = some g)
    (hd : d.eval ρ ≤ 0) (hf : f.eval ρ ≤ 0) : g.eval ρ ≤ 0 := by
  unfold elimPair at h
  split at h
  · rename_i p _
    split at h
    · rename_i q _
      cases h
      have h0 : (((d.scale (q.2.natAbs : Int)).add (f.scale (p.2.natAbs : Int))).norm).eval ρ ≤ 0 := by
        rw [Lin.eval_norm, Lin.eval_add, Lin.eval_scale, Lin.eval_scale]
        have h1 : (0 : Int) ≤ (q.2.natAbs : Int) := Int.natCast_nonneg _
        have h2 : (0 : Int) ≤ (p.2.natAbs : Int) := Int.natCast_nonneg _
        have h3 := Int.mul_nonpos_of_nonneg_of_nonpos h1 hd
        have h4 := Int.mul_nonpos_of_nonneg_of_nonpos h2 hf
        omega
      cases ht : tighten (((d.scale (q.2.natAbs : Int)).add (f.scale (p.2.natAbs : Int))).norm) with
      | none => simpa [ht] using h0
      | some g' => simpa [ht] using tighten_sound ht h0
    · cases h
  · cases h

/-- `infeasibleWith` is sound: where both lists of facts hold, neither they nor any sum of a fact
of `gs` and one of `combos fs` is refuted by the box. -/
theorem infeasibleWith_sound {fs gs : Facts} {box : Box} {ρ : Atom → Int} (hf : Holds ρ fs)
    (hg : Holds ρ gs) (hb : BoxOK box ρ) : infeasibleWith fs gs box = false := by
  unfold infeasibleWith
  rw [infeasible_sound (fun f hm => (List.mem_append.mp hm).elim (hf f) (hg f)) hb, Bool.false_or,
    List.any_eq_false]
  intro g hgm
  have h3 : g.eval ρ ≤ 0 := by
    unfold goalSteps at hgm
    rcases List.mem_append.mp hgm with h | h
    · exact hg g h
    · obtain ⟨g0, hg0, hm⟩ := List.mem_flatMap.mp h
      obtain ⟨f0, hf0, he⟩ := List.mem_filterMap.mp hm
      exact elimPair_sound he (hg g0 hg0) (hf f0 hf0)
  rw [Bool.not_eq_true, List.any_eq_false]
  intro f hfm
  cases hu : upperI box ((g.add f).scale (-1)) with
  | none => simp
  | some u =>
      have h1 := upperI_sound hb hu
      have h2 := combos_sound hf f hfm
      rw [Lin.eval_scale, Lin.eval_add] at h1
      simp only [decide_eq_true_eq]
      omega

/-- `atMost0` is sound: under facts that hold in the box, `t ≤ 0`. -/
theorem atMost0_sound {fs : Facts} {box : Box} {ρ : Atom → Int} {t : Lin} (hf : Holds ρ fs)
    (hb : BoxOK box ρ) (h : atMost0 fs box t = true) : t.eval ρ ≤ 0 := by
  unfold atMost0 at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · cases hu : upper fs box t with
    | none => simp [hu] at h
    | some u =>
      simp only [hu, decide_eq_true_eq] at h
      have := upper_sound hf hb hu
      omega
  · refine Classical.byContradiction fun hc => ?_
    have hg : Holds ρ [(t.scale (-1)).add (.const 1)] := by
      intro g hg
      simp only [List.mem_singleton] at hg
      subst hg
      rw [Lin.eval_add, Lin.eval_scale, Lin.eval_const]
      omega
    rw [infeasibleWith_sound hf hg hb] at h
    exact Bool.false_ne_true h

/-- `atLeast1` is sound: under facts that hold in the box, `t ≥ 1`. -/
theorem atLeast1_sound {fs : Facts} {box : Box} {ρ : Atom → Int} {t : Lin} (hf : Holds ρ fs)
    (hb : BoxOK box ρ) (h : atLeast1 fs box t = true) : 1 ≤ t.eval ρ := by
  unfold atLeast1 at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · cases hl : lower fs box t with
    | none => simp [hl] at h
    | some v =>
      simp only [hl, decide_eq_true_eq] at h
      have := lower_sound hf hb hl
      omega
  · refine Classical.byContradiction fun hc => ?_
    have hg : Holds ρ [t] := by
      intro g hg
      simp only [List.mem_singleton] at hg
      subst hg
      omega
    rw [infeasibleWith_sound hf hg hb] at h
    exact Bool.false_ne_true h

/-- The relational domain is sound: where the facts hold and the atoms lie in their
intervals, the value of an expression lies in its relational interval. -/
theorem relItv_sound {p : Program} {fs : Facts} {box : Box} {ρ : Atom → Int} (hf : Holds ρ fs) (hb : BoxOK box ρ)
    {e : Expr} {n : Int} (he : ival ρ e = some n) : (relItv p fs box e).mem n := by
  unfold relItv
  cases hl : linOf p e with
  | none => exact Itv.mem_top n
  | some l =>
      have := linOf_sound p ρ e l hl
      rw [he] at this; cases this
      exact ⟨fun v hv => lower_sound hf hb hv, fun u hu => upper_sound hf hb hu⟩

/-! ## Collecting facts -/



/-- The reference truth of a linear condition. -/
def cval (ρ : Atom → Int) : Expr → Option Bool
  | .prim .le [l, r] => do pure (decide ((← ival ρ l) ≤ (← ival ρ r)))
  | .prim .lt [l, r] => do pure (decide ((← ival ρ l) < (← ival ρ r)))
  | .prim .eq [l, r] => do pure (decide ((← ival ρ l) = (← ival ρ r)))
  | .prim .and [p, q] => do pure ((← cval ρ p) && (← cval ρ q))
  | .prim .not [p] => do pure (!(← cval ρ p))
  | _ => none

theorem diffFact_sound {p : Program} {ρ : Atom → Int} {l r : Expr} {k x y : Int} (hl : ival ρ l = some x)
    (hr : ival ρ r = some y) (hxy : x - y ≤ k) : Holds ρ (diffFact p l r k) := by
  unfold diffFact
  cases ha : linOf p l <;> cases hb : linOf p r <;> simp [Holds]
  rename_i a b
  have e1 := linOf_sound p ρ l a ha; have e2 := linOf_sound p ρ r b hb
  rw [hl] at e1; rw [hr] at e2; cases e1; cases e2
  simp [Lin.eval_add, Lin.eval_sub, Lin.eval_const]; omega

theorem holds_append {ρ : Atom → Int} {a b : Facts} (ha : Holds ρ a) (hb : Holds ρ b) : Holds ρ (a ++ b) := by
  intro f hf; rcases List.mem_append.mp hf with h | h
  · exact ha f h
  · exact hb f h

theorem ival2 {ρ : Atom → Int} {l r : Expr} {g : Int → Int → Bool} {b : Bool}
    (h : (do pure (g (← ival ρ l) (← ival ρ r)) : Option Bool) = some b) :
    ∃ x y, ival ρ l = some x ∧ ival ρ r = some y ∧ g x y = b := by
  cases hl : ival ρ l <;> cases hr : ival ρ r <;> simp_all [bind, Option.bind, pure]

/-- A condition that holds yields facts that hold. -/
theorem factsOf_sound (pg : Program) (ρ : Atom → Int) (c : Expr) : cval ρ c = some true → Holds ρ (factsOf pg c) := by
  fun_induction factsOf pg c with
  | case1 l r =>
      intro h; obtain ⟨x, y, hx, hy, hg⟩ := ival2 (g := fun x y => decide (x ≤ y)) h
      exact diffFact_sound hx hy (by simp at hg; omega)
  | case2 l r =>
      intro h; obtain ⟨x, y, hx, hy, hg⟩ := ival2 (g := fun x y => decide (x < y)) h
      exact diffFact_sound hx hy (by simp at hg; omega)
  | case3 l r =>
      intro h; obtain ⟨x, y, hx, hy, hg⟩ := ival2 (g := fun x y => decide (x = y)) h
      simp at hg
      exact holds_append (diffFact_sound hx hy (by omega)) (diffFact_sound hy hx (by omega))
  | case4 p q ihp ihq =>
      intro h
      simp only [cval, bind, Option.bind, pure] at h
      cases hp : cval ρ p with
      | none => simp [hp] at h
      | some bp =>
        cases hq : cval ρ q with
        | none => simp [hp, hq] at h
        | some bq =>
          simp [hp, hq] at h; obtain ⟨rfl, rfl⟩ := h; exact holds_append (ihp hp) (ihq hq)
  | case5 l r =>
      intro h
      simp only [cval, bind, Option.bind, pure] at h
      cases hc : ival ρ l <;> cases hd : ival ρ r <;> simp_all
      exact diffFact_sound hd hc (by omega)
  | case6 l r =>
      intro h
      simp only [cval, bind, Option.bind, pure] at h
      cases hc : ival ρ l <;> cases hd : ival ρ r <;> simp_all
      exact diffFact_sound hd hc (by omega)
  | case7 => intro _; simp [Holds]

/-! ## Assignments -/





theorem sumT_congr {ρ ρ' : Atom → Int} : ∀ ts : Terms, (∀ p ∈ ts, ρ' p.1 = ρ p.1) → sumT ρ' ts = sumT ρ ts
  | [], _ => rfl
  | (x, k) :: ts, h => by
      simp only [sumT]
      rw [h (x, k) (List.mem_cons_self ..), sumT_congr ts (fun p hp => h p (List.mem_cons_of_mem _ hp))]

theorem eval_unmentioned {ρ ρ' : Atom → Int} {x : String} (hρ : ∀ a, mentionsA x a = false → ρ' a = ρ a)
    {l : Lin} (hm : l.mentions x = false) : l.eval ρ' = l.eval ρ := by
  simp only [Lin.eval]
  rw [sumT_congr l.ts (fun p hp => hρ p.1 (by
    simp only [Lin.mentions, List.any_eq_false] at hm
    simpa using hm p hp))]

/-- After `x = e` (the new valuation `ρ'` changes only atoms of `x`, and gives `x` the value
`e` had before the assignment), the facts `assignFacts` keeps and adds hold. -/
theorem assign_sound {p : Program} {ρ ρ' : Atom → Int} {fs : Facts} {x : String} {e : Expr} {n : Int}
    (hf : Holds ρ fs) (hρ : ∀ a, mentionsA x a = false → ρ' a = ρ a) (he : ival ρ e = some n)
    (hx : ρ' (x, []) = n) : Holds ρ' (assignFacts p x e fs) := by
  have hk : Holds ρ' (kill x fs) := by
    intro f hm
    simp only [kill, List.mem_filter, Bool.not_eq_true'] at hm
    rw [eval_unmentioned hρ hm.2]; exact hf f hm.1
  unfold assignFacts
  cases hl : linOf p e with
  | none => exact hk
  | some l =>
      simp only
      split
      · exact hk
      · rename_i hm
        have hm : l.mentions x = false := by simpa using hm
        have hv := linOf_sound p ρ e l hl
        rw [he] at hv; cases hv
        have hd : ((Lin.atom (x, [])).sub l).eval ρ' = 0 := by
          rw [Lin.eval_sub, Lin.eval_atom, eval_unmentioned hρ hm, hx]; omega
        intro f hm'
        simp only [List.mem_cons] at hm'
        rcases hm' with rfl | rfl | h
        · omega
        · rw [Lin.eval_scale, hd]; decide
        · exact hk f h

/-! ## Facts through flows (finding #1332, stage A)

Each of `elimVar`, `popFacts`, `entails`, `factsJoin`, `killAll` gives facts that hold wherever
the facts it starts from do (`factsJoin`: wherever either branch's do): no interval and no
frame is read. -/

theorem elimOn_sound {ρ : Atom → Int} {p q : Int} {d f : Lin} (hd : d.eval ρ ≤ 0) (hf : f.eval ρ ≤ 0) :
    (elimOn p q d f).eval ρ ≤ 0 := by
  unfold elimOn
  have h1 : (((d.scale (q.natAbs : Int)).add (f.scale (p.natAbs : Int))).norm).eval ρ ≤ 0 := by
    rw [Lin.eval_norm, Lin.eval_add, Lin.eval_scale, Lin.eval_scale]
    have a1 : (q.natAbs : Int) * d.eval ρ ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hd
    have a2 : (p.natAbs : Int) * f.eval ρ ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hf
    omega
  generalize ((d.scale (q.natAbs : Int)).add (f.scale (p.natAbs : Int))).norm = g at h1 ⊢
  cases ht : tighten g with
  | none => simpa [ht] using h1
  | some t => simpa [ht] using tighten_sound ht h1

theorem elimVar_sound {ρ : Atom → Int} {fs : Facts} (x : String) (h : Holds ρ fs) : Holds ρ (elimVar x fs) := by
  intro g hg
  unfold elimVar at hg
  simp only [List.mem_append] at hg
  rcases hg with hg | hg
  · exact h g (List.mem_filter.mp hg).1
  · obtain ⟨d, hd, hg⟩ := List.mem_flatMap.mp (List.mem_of_mem_take hg)
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
    exact elimOn_sound (h d (List.mem_filter.mp hd).1) (h f (List.mem_filter.mp hf).1)

theorem foldl_elimVar_sound {ρ : Atom → Int} : ∀ (xs : List String) (fs : Facts), Holds ρ fs →
    Holds ρ (xs.foldl (fun acc x => elimVar x acc) fs)
  | [], _, h => h
  | x :: xs, fs, h => foldl_elimVar_sound xs _ (elimVar_sound x h)

theorem popFacts_sound {ρ : Atom → Int} {fs : Facts} {sb st : AState} (h : Holds ρ fs) :
    Holds ρ (popFacts fs sb st) := by
  intro g hg
  unfold popFacts keepIn at hg
  exact foldl_elimVar_sound _ _ h g (List.mem_filter.mp hg).1

theorem entails_sound {ρ : Atom → Int} {fs : Facts} {g : Lin} (h : Holds ρ fs) (he : entails fs g = true) :
    g.eval ρ ≤ 0 := by
  have hn : ∀ f ∈ fs.map Lin.norm, f.eval ρ ≤ 0 := by
    intro f hf
    obtain ⟨f0, hf0, rfl⟩ := List.mem_map.mp hf
    rw [Lin.eval_norm]; exact h f0 hf0
  have hg : g.eval ρ = g.norm.eval ρ := (Lin.eval_norm ρ g).symm
  unfold entails at he
  simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, ne_eq] at he
  rcases he with ⟨f, hf, hts, hc⟩ | ⟨⟨hne, hlen⟩, f1, hf1, f2, hf2, i, hi, j, hj, hts, hc⟩
  · have := hn f hf
    rw [hg]
    simp only [Lin.eval] at this ⊢
    rw [hts] at this
    omega
  · have a1 := hn f1 hf1
    have a2 := hn f2 hf2
    have s1 : (((f1.scale ((i + 1 : Nat) : Int)).add (f2.scale ((j + 1 : Nat) : Int))).norm).eval ρ ≤ 0 := by
      rw [Lin.eval_norm, Lin.eval_add, Lin.eval_scale, Lin.eval_scale]
      have b1 : (((i + 1 : Nat) : Int)) * f1.eval ρ ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) a1
      have b2 : (((j + 1 : Nat) : Int)) * f2.eval ρ ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) a2
      omega
    rw [hg]
    generalize ((f1.scale ((i + 1 : Nat) : Int)).add (f2.scale ((j + 1 : Nat) : Int))).norm = s at s1 hts hc
    simp only [Lin.eval] at s1 ⊢
    rw [hts] at s1
    omega

theorem factsJoin_left {ρ : Atom → Int} {a b : Facts} (h : Holds ρ a) : Holds ρ (factsJoin a b) := by
  intro g hg
  unfold factsJoin at hg
  simp only [List.mem_append, List.mem_filter, Bool.and_eq_true] at hg
  rcases hg with hg | hg
  · exact h g hg.1
  · exact entails_sound h hg.2.2

theorem factsJoin_right {ρ : Atom → Int} {a b : Facts} (h : Holds ρ b) : Holds ρ (factsJoin a b) := by
  intro g hg
  unfold factsJoin at hg
  simp only [List.mem_append, List.mem_filter, Bool.and_eq_true] at hg
  rcases hg with hg | hg
  · exact entails_sound h hg.2
  · exact h g hg.1

theorem killAll_sub {xs : List String} {fs : Facts} {g : Lin} (h : g ∈ killAll xs fs) : g ∈ fs :=
  (List.mem_filter.mp h).1

theorem killAll_unm {xs : List String} {fs : Facts} {g : Lin} (h : g ∈ killAll xs fs) :
    ∀ x ∈ xs, g.mentions x = false := by
  intro x hx
  have := (List.mem_filter.mp h).2
  simpa using List.all_eq_true.mp this x hx

theorem eval_unmentionedL {ρ ρ' : Atom → Int} {xs : List String}
    (hρ : ∀ a, (∀ x ∈ xs, mentionsA x a = false) → ρ' a = ρ a)
    {l : Lin} (hm : ∀ x ∈ xs, l.mentions x = false) : l.eval ρ' = l.eval ρ := by
  simp only [Lin.eval]
  rw [sumT_congr l.ts (fun p hp => hρ p.1 (fun x hx => by
    have := hm x hx
    simp only [Lin.mentions, List.any_eq_false] at this
    simpa using this p hp))]


end Core.Proof.RelDom
