/-
Featherweight Brava — soundness of the interval domain (towards T7).

T7 says the proof layer (`Proof`) is sound against evaluation (`Eval`):
each abstract step over-approximates the concrete one. These are the
lemmas at the bottom of that argument: what an interval means
(`Itv.mem`), and that every interval operation the analysis uses keeps
the concrete result inside the abstract one. Each lemma is named after the
operation and the obligation of R-00-VERIFY-4 it serves.
-/
import Featherweight.Proof

namespace Core.Proof.Itv

/-- `n` lies in the interval `i` (an absent end is infinite). -/
def mem (i : Itv) (n : Int) : Prop :=
  (∀ l, i.lo = some l → l ≤ n) ∧ (∀ h, i.hi = some h → n ≤ h)

theorem mem_top (n : Int) : top.mem n := by
  simp [mem, top]

theorem mem_pt (n : Int) : (pt n).mem n := by
  simp [mem, pt]

theorem mem_range {lo hi n : Int} (h₁ : lo ≤ n) (h₂ : n ≤ hi) : (range lo hi).mem n := by
  simp [mem, range]; omega

/-- Addition: obligation 1 (ranges) is checked on the abstract sum. -/
theorem add_mem {a b : Itv} {x y : Int} (ha : a.mem x) (hb : b.mem y) :
    (a.add b).mem (x + y) := by
  obtain ⟨hal, hah⟩ := ha
  obtain ⟨hbl, hbh⟩ := hb
  constructor
  · intro l hl
    simp only [add] at hl
    cases h1 : a.lo <;> cases h2 : b.lo <;> simp_all [Option.bind]
    omega
  · intro h hh
    simp only [add] at hh
    cases h1 : a.hi <;> cases h2 : b.hi <;> simp_all [Option.bind]
    omega

theorem neg_mem {a : Itv} {x : Int} (ha : a.mem x) : a.neg.mem (-x) := by
  obtain ⟨hal, hah⟩ := ha
  constructor
  · intro l hl
    simp only [neg] at hl
    cases h1 : a.hi <;> simp_all
    omega
  · intro h hh
    simp only [neg] at hh
    cases h1 : a.lo <;> simp_all
    omega

theorem sub_mem {a b : Itv} {x y : Int} (ha : a.mem x) (hb : b.mem y) :
    (a.sub b).mem (x - y) := by
  have := add_mem ha (neg_mem hb)
  simpa [sub, Int.sub_eq_add_neg] using this

/-- Join: the abstraction of two paths meeting covers both (`if`, `case`). -/
theorem join_mem_left {a b : Itv} {x : Int} (ha : a.mem x) : (a.join b).mem x := by
  obtain ⟨hal, hah⟩ := ha
  constructor
  · intro l hl
    simp only [join] at hl
    cases h1 : a.lo <;> cases h2 : b.lo <;> simp_all [Option.bind]
    omega
  · intro h hh
    simp only [join] at hh
    cases h1 : a.hi <;> cases h2 : b.hi <;> simp_all [Option.bind]
    omega

theorem join_comm (a b : Itv) : a.join b = b.join a := by
  cases a with | mk alo ahi => cases b with | mk blo bhi =>
  cases alo <;> cases ahi <;> cases blo <;> cases bhi <;>
    simp [join, Option.bind, Int.min_comm, Int.max_comm]

theorem join_mem_right {a b : Itv} {x : Int} (hb : b.mem x) : (a.join b).mem x := by
  rw [join_comm]; exact join_mem_left hb

/-- Meet: narrowing by a path condition keeps every value that satisfies it. -/
theorem meet_mem {a b : Itv} {x : Int} (ha : a.mem x) (hb : b.mem x) : (a.meet b).mem x := by
  obtain ⟨hal, hah⟩ := ha
  obtain ⟨hbl, hbh⟩ := hb
  constructor
  · intro l hl
    simp only [meet] at hl
    cases h1 : a.lo <;> cases h2 : b.lo <;> simp_all
    · omega
  · intro h hh
    simp only [meet] at hh
    cases h1 : a.hi <;> cases h2 : b.hi <;> simp_all
    · omega

/-- An empty interval has no members: an infeasible path really is. -/
theorem not_mem_of_isEmpty {a : Itv} {x : Int} (he : a.isEmpty = true) : ¬ a.mem x := by
  intro ⟨hl, hh⟩
  simp only [isEmpty] at he
  cases h1 : a.lo <;> cases h2 : a.hi <;> simp_all
  omega

/-- Inclusion: obligation 1 — a binding is proven when the abstract value
lies inside the target type's range, so the concrete value does too. -/
theorem mem_of_subset {a b : Itv} {x : Int} (hs : a.subset b = true) (ha : a.mem x) :
    b.mem x := by
  simp only [subset] at hs
  rcases Bool.or_eq_true_iff.mp hs with he | hs
  · exact absurd ha (not_mem_of_isEmpty he)
  obtain ⟨hal, hah⟩ := ha
  simp only [Bool.and_eq_true] at hs
  obtain ⟨hlo, hhi⟩ := hs
  constructor
  · intro l hl
    rw [hl] at hlo
    cases h1 : a.lo <;> simp_all
    omega
  · intro h hh
    rw [hh] at hhi
    cases h1 : a.hi <;> simp_all
    omega

/-- Obligation 1 for a range with excluded intervals (R-02-EXCEPT-1): an interval that misses
every one of them holds no excluded value. -/
theorem missesAll_mem {ex : List (Int × Int)} {a : Itv} {n : Int} (hs : a.missesAll ex = true)
    (ha : a.mem n) : inExcept ex n = false := by
  simp only [missesAll, List.all_eq_true] at hs
  simp only [inExcept, List.any_eq_false]
  intro p hp hin
  have hx := hs p hp
  obtain ⟨hl, hh⟩ := ha
  cases h1 : a.lo <;> cases h2 : a.hi <;> simp only [h1, h2, Bool.false_eq_true] at hx
  rename_i x y
  have := hl x h1; have := hh y h2
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hx hin
  omega

/-- Obligation 3: a divisor whose interval does not contain 0 is never 0. -/
theorem ne_zero_of_not_has {b : Itv} {y : Int} (hn : b.has 0 = false) (hb : b.mem y) :
    y ≠ 0 := by
  intro hy
  subst hy
  simp only [has, Bool.not_eq_false'] at hn
  exact not_mem_of_isEmpty hn (meet_mem hb (mem_pt 0))

/-- Path conditions (R-00-VERIFY-5): on the branch where `x < y` (or
`x <= y`) holds, `x` lies below the interval of `y`, and `y` above that of
`x` — the narrowing `refine` applies. -/
theorem below_mem {b : Itv} {x y : Int} (strict : Bool) (hb : b.mem y)
    (hxy : if strict then x < y else x ≤ y) : (below b strict).mem x := by
  obtain ⟨_, hbh⟩ := hb
  constructor
  · intro l hl; simp [below] at hl
  · intro h hh
    simp only [below] at hh
    cases h1 : b.hi <;> simp_all
    cases strict <;> simp_all <;> omega

theorem above_mem {a : Itv} {x y : Int} (strict : Bool) (ha : a.mem x)
    (hxy : if strict then x < y else x ≤ y) : (above a strict).mem y := by
  obtain ⟨hal, _⟩ := ha
  constructor
  · intro l hl
    simp only [above] at hl
    cases h1 : a.lo <;> simp_all
    cases strict <;> simp_all <;> omega
  · intro h hh; simp [above] at hh

/-! ## Multiplication, quotient and remainder (obligations 1 and 3) -/

theorem mul_between {w X x : Int} (y : Int) (h1 : w ≤ x) (h2 : x ≤ X) :
    min (w * y) (X * y) ≤ x * y ∧ x * y ≤ max (w * y) (X * y) := by
  rcases Int.le_total 0 y with hy | hy
  · have := Int.mul_le_mul_of_nonneg_right h1 hy
    have := Int.mul_le_mul_of_nonneg_right h2 hy
    omega
  · have := Int.mul_le_mul_of_nonpos_right h1 hy
    have := Int.mul_le_mul_of_nonpos_right h2 hy
    omega

theorem mul_between' {y Z z : Int} (x : Int) (h1 : y ≤ z) (h2 : z ≤ Z) :
    min (x * y) (x * Z) ≤ x * z ∧ x * z ≤ max (x * y) (x * Z) := by
  have := mul_between x h1 h2
  simp only [Int.mul_comm] at this ⊢
  exact this

theorem mul_mem {a b : Itv} {x y : Int} (ha : a.mem x) (hb : b.mem y) :
    (a.mul b).mem (x * y) := by
  obtain ⟨alo, ahi⟩ := a
  obtain ⟨blo, bhi⟩ := b
  obtain ⟨hal, hah⟩ := ha
  obtain ⟨hbl, hbh⟩ := hb
  cases alo with
  | none => simp [mul, mem_top]
  | some w => cases ahi with
    | none => simp [mul, mem_top]
    | some X => cases blo with
      | none => simp [mul, mem_top]
      | some y0 => cases bhi with
        | none => simp [mul, mem_top]
        | some z =>
          simp only [Option.some.injEq, forall_eq'] at hal hah hbl hbh
          have e1 := mul_between y hal hah
          have e2 := mul_between' w hbl hbh
          have e3 := mul_between' X hbl hbh
          simp only [mul, mem, range, List.foldl, Option.some.injEq, forall_eq']
          generalize x * y = p at *
          generalize w * y = q1 at *
          generalize X * y = q2 at *
          generalize w * y0 = r1 at *
          generalize w * z = r2 at *
          generalize X * y0 = r3 at *
          generalize X * z = r4 at *
          omega


theorem ediv_divisor_mono {a b c : Int} (hb : 0 < b) (h : b ≤ c) :
    (0 ≤ a → a / c ≤ a / b) ∧ (a < 0 → a / b ≤ a / c) := by
  have hc : 0 < c := by omega
  constructor
  · intro ha
    rw [Int.le_ediv_iff_mul_le hb]
    have h1 := Int.ediv_mul_le a (show c ≠ 0 by omega)
    have h2 : 0 ≤ a / c := Int.ediv_nonneg ha (by omega)
    have h3 := Int.mul_le_mul_of_nonneg_left h h2
    omega
  · intro ha
    rw [Int.le_ediv_iff_mul_le hc]
    have h1 := Int.ediv_mul_le a (show b ≠ 0 by omega)
    have h2 : a / b < 0 := Int.ediv_neg_of_neg_of_pos ha hb
    have h3 := Int.mul_le_mul_of_nonpos_left (show a / b ≤ 0 by omega) h
    omega

/-- With the divisor in `y..z`, `a / d` lies between `a / y` and `a / z`. -/
theorem ediv_divisor_btw (a : Int) {y d z : Int} (hy : 0 < y) (h1 : y ≤ d) (h2 : d ≤ z) :
    min (a / y) (a / z) ≤ a / d ∧ a / d ≤ max (a / y) (a / z) := by
  have m1 := ediv_divisor_mono (a := a) hy h1
  have m2 := ediv_divisor_mono (a := a) (show 0 < d by omega) h2
  by_cases ha : 0 ≤ a
  · have := m1.1 ha; have := m2.1 ha; omega
  · have := m1.2 (by omega); have := m2.2 (by omega); omega

/-- The quotient by a positive divisor: extremes at the corners. -/
theorem ediv_corner_pos {w X x y d z : Int} (hx1 : w ≤ x) (hx2 : x ≤ X)
    (hd1 : y ≤ d) (hd2 : d ≤ z) (hy : 0 < y) :
    min (min (min (w / y) (w / z)) (X / y)) (X / z) ≤ x / d ∧
    x / d ≤ max (max (max (w / y) (w / z)) (X / y)) (X / z) := by
  have e1 := Int.ediv_le_ediv (show 0 < d by omega) hx1
  have e2 := Int.ediv_le_ediv (show 0 < d by omega) hx2
  have e3 := ediv_divisor_btw w hy hd1 hd2
  have e4 := ediv_divisor_btw X hy hd1 hd2
  generalize x / d = p at *
  generalize w / d = q1 at *
  generalize X / d = q2 at *
  generalize w / y = r1 at *
  generalize w / z = r2 at *
  generalize X / y = r3 at *
  generalize X / z = r4 at *
  omega

theorem ediv_corner {w X x y d z : Int} (hx1 : w ≤ x) (hx2 : x ≤ X)
    (hd1 : y ≤ d) (hd2 : d ≤ z) (hs : 0 < y ∨ z < 0) :
    min (min (min (w / y) (w / z)) (X / y)) (X / z) ≤ x / d ∧
    x / d ≤ max (max (max (w / y) (w / z)) (X / y)) (X / z) := by
  rcases hs with hy | hz
  · exact ediv_corner_pos hx1 hx2 hd1 hd2 hy
  · have h := ediv_corner_pos (y := -z) (d := -d) (z := -y) hx1 hx2 (by omega) (by omega) (by omega)
    have n : ∀ a b : Int, a / b = -(a / -b) := fun a b => by
      rw [Int.ediv_neg, Int.neg_neg]
    rw [n x d, n w y, n w z, n X y, n X z]
    generalize x / -d = p at *
    generalize w / -y = r1 at *
    generalize w / -z = r2 at *
    generalize X / -y = r3 at *
    generalize X / -z = r4 at *
    omega

/-- By a non-zero divisor a quotient is no larger in size than the dividend. -/
theorem natAbs_ediv_le (x d : Int) (hd : d ≠ 0) : (x / d).natAbs ≤ x.natAbs := by
  have key : ∀ e : Int, 0 < e → (x / e).natAbs ≤ x.natAbs := by
    intro e he
    by_cases hx : 0 ≤ x
    · have := Int.ediv_le_self e hx
      have := Int.ediv_nonneg hx (Int.le_of_lt he)
      omega
    · replace hx : x < 0 := by omega
      have h1 := Int.ediv_neg_of_neg_of_pos hx he
      have h2 : x ≤ x / e := by
        rw [Int.le_ediv_iff_mul_le he]
        have := Int.mul_le_mul_of_nonpos_left (Int.le_of_lt hx) (show 1 ≤ e by omega)
        omega
      omega
  rcases Int.lt_or_gt_of_ne hd with h | h
  · have := key (-d) (by omega)
    rw [Int.ediv_neg] at this
    omega
  · exact key d h

theorem emod_bounds (x d : Int) (hd : d ≠ 0) : 0 ≤ x % d ∧ x % d < d.natAbs :=
  ⟨Int.emod_nonneg x hd, Int.emod_lt x hd⟩


/-- The abstract quotient when both intervals are finite (`aprim .quot`):
the extremes are at the corners. -/
theorem quot_corner_mem {w X y z x d : Int} (hx1 : w ≤ x) (hx2 : x ≤ X)
    (hd1 : y ≤ d) (hd2 : d ≤ z) (hs : 0 < y ∨ z < 0) :
    (range ([w.ediv y, w.ediv z, X.ediv y, X.ediv z].foldl min (w.ediv y))
      ([w.ediv y, w.ediv z, X.ediv y, X.ediv z].foldl max (w.ediv y))).mem (x.ediv d) := by
  have h := ediv_corner hx1 hx2 hd1 hd2 hs
  simp only [List.foldl, mem, range, Option.some.injEq, forall_eq']
  change min (min (min (min (w / y) (w / y)) (w / z)) (X / y)) (X / z) ≤ x / d ∧
    x / d ≤ max (max (max (max (w / y) (w / y)) (w / z)) (X / y)) (X / z)
  generalize x / d = p at *
  generalize w / y = r1 at *
  generalize w / z = r2 at *
  generalize X / y = r3 at *
  generalize X / z = r4 at *
  omega

/-! ## Rounded decimal quotient (`roundDiv`, R-09-DIV-6) -/

/-- A rounded quotient by a positive divisor is the floor `n / d` or, when the
division is inexact, `n / d + 1`, whatever the mode. -/
theorem roundQ_cases (m : RoundMode) (n d : Int) :
    roundQ m n d = n / d ∨ (n % d ≠ 0 ∧ roundQ m n d = n / d + 1) := by
  unfold roundQ
  dsimp only
  split
  · exact .inl rfl
  · rename_i hr
    cases m <;> dsimp only <;> (repeat' split) <;> simp_all

/-- By a positive divisor, `-((-n) / d)` is the ceiling of `n / d`. -/
theorem neg_ediv_pos {n d : Int} (hd : 0 < d) :
    (n % d = 0 → (-n) / d = -(n / d)) ∧ (n % d ≠ 0 → (-n) / d = -(n / d) - 1) := by
  obtain ⟨he, h0, hlt⟩ := (Int.ediv_emod_unique (a := n) hd).mp ⟨rfl, rfl⟩
  constructor
  · intro hz
    refine ((Int.ediv_emod_unique (r := 0) hd).mpr ⟨?_, ?_, ?_⟩).1
    · rw [Int.mul_neg]; omega
    · omega
    · omega
  · intro hz
    refine ((Int.ediv_emod_unique (r := d - n % d) hd).mpr ⟨?_, ?_, ?_⟩).1
    · rw [Int.mul_sub, Int.mul_neg]; omega
    · omega
    · omega

/-- By a positive divisor, a rounded quotient lies between the floor `n / d`
and the ceiling `-((-n) / d)` of the exact one. -/
theorem roundQ_bounds (m : RoundMode) {n d : Int} (hd : 0 < d) :
    n / d ≤ roundQ m n d ∧ roundQ m n d ≤ -((-n) / d) := by
  have hc := neg_ediv_pos (n := n) hd
  rcases roundQ_cases m n d with h | ⟨hr, h⟩ <;> rw [h]
  · by_cases hz : n % d = 0
    · rw [hc.1 hz]; omega
    · rw [hc.2 hz]; omega
  · rw [hc.2 hr]; omega

/-- By a divisor of either sign, a rounded quotient lies between the floor and
the ceiling of the exact quotient: `n / d` and `-((-n) / d)`, in the order the
divisor's sign gives them. -/
theorem roundDivInt_bounds (m : RoundMode) {n d : Int} :
    (0 < d → n / d ≤ roundDivInt m n d ∧ roundDivInt m n d ≤ -((-n) / d)) ∧
    (d < 0 → -((-n) / d) ≤ roundDivInt m n d ∧ roundDivInt m n d ≤ n / d) := by
  constructor
  · intro hd
    simp only [roundDivInt, show ¬ d < 0 by omega, ↓reduceIte]
    exact roundQ_bounds m hd
  · intro hd
    simp only [roundDivInt, hd, ↓reduceIte]
    have := roundQ_bounds m (n := -n) (show 0 < -d by omega)
    rw [Int.ediv_neg, Int.ediv_neg, Int.neg_neg, Int.neg_neg] at this
    exact this

/-- The abstract rounded quotient (`aprim .roundDiv`, `Itv.roundDiv`): from
the corners of the floor and the ceiling. -/
theorem roundDiv_mem (m : RoundMode) {w X y z n d : Int} (hx1 : w ≤ n) (hx2 : n ≤ X)
    (hd1 : y ≤ d) (hd2 : d ≤ z) (hs : 0 < y ∨ z < 0) :
    (roundDiv w X y z).mem (roundDivInt m n d) := by
  have c1 := quot_corner_mem hx1 hx2 hd1 hd2 hs
  have c2 := quot_corner_mem (show -X ≤ -n by omega) (show -n ≤ -w by omega) hd1 hd2 hs
  have e1 : cornerMin w X y z ≤ n / d := c1.1 _ rfl
  have e2 : n / d ≤ cornerMax w X y z := c1.2 _ rfl
  have e3 : cornerMin (-X) (-w) y z ≤ (-n) / d := c2.1 _ rfl
  have e4 : (-n) / d ≤ cornerMax (-X) (-w) y z := c2.2 _ rfl
  have hb := roundDivInt_bounds m (n := n) (d := d)
  unfold roundDiv
  split
  · have := hb.1 (by omega)
    exact mem_range (by omega) (by omega)
  · have := hb.2 (by omega)
    exact mem_range (by omega) (by omega)

/-- Scaling by a positive constant keeps an interval's ends in order. -/
theorem scale_le {a b c : Int} (h : a ≤ b) (hc : 0 < c) : a * c ≤ b * c :=
  Int.mul_le_mul_of_nonneg_right h (by omega)

/-- Scaling by a positive constant keeps a divisor's sign. -/
theorem scale_sign {y z c : Int} (hs : 0 < y ∨ z < 0) (hc : 0 < c) : 0 < y * c ∨ z * c < 0 := by
  rcases hs with h | h
  · exact .inl (Int.mul_pos h hc)
  · exact .inr (Int.mul_neg_of_neg_of_pos h hc)

theorem pow10_pos (k : Nat) : (0 : Int) < 10 ^ k := Int.pow_pos (by decide)

/-- The abstract quotient when an end is infinite: at most `|a|` in size. -/
theorem quot_mag_mem {a : Itv} {m : Nat} {x d : Int} (hm : a.mag = some m) (ha : a.mem x)
    (hd : d ≠ 0) : (range (-(m : Int)) m).mem (x.ediv d) := by
  obtain ⟨alo, ahi⟩ := a
  obtain ⟨hal, hah⟩ := ha
  cases alo <;> cases ahi <;> simp [mag] at hm
  rename_i l h
  simp only [Option.some.injEq, forall_eq'] at hal hah
  have := natAbs_ediv_le x d hd
  change ((x / d).natAbs) ≤ x.natAbs at this
  simp only [mem, range, Option.some.injEq, forall_eq']
  change -(m : Int) ≤ x / d ∧ x / d ≤ m
  omega

/-- The abstract remainder: `0 ≤ x mod y < |y| ≤ mag b`. -/
theorem rem_mag_mem {b : Itv} {m : Nat} {x y : Int} (hm : b.mag = some m) (hb : b.mem y)
    (hy : y ≠ 0) : (range 0 ((m : Int) - 1)).mem (x.emod y) := by
  obtain ⟨blo, bhi⟩ := b
  obtain ⟨hbl, hbh⟩ := hb
  cases blo <;> cases bhi <;> simp [mag] at hm
  simp only [Option.some.injEq, forall_eq'] at hbl hbh
  have := emod_bounds x y hy
  simp only [mem, range, Option.some.injEq, forall_eq']
  change 0 ≤ x % y ∧ x % y ≤ (m : Int) - 1
  omega

theorem rem_nonneg_mem {x y : Int} (hy : y ≠ 0) : ({ lo := some 0 } : Itv).mem (x.emod y) := by
  have := emod_bounds x y hy
  simp only [mem, Option.some.injEq, forall_eq', reduceCtorEq, false_implies,
    implies_true, and_true]
  exact this.1

/-- `midpoint` of two positions lies between them, so in the join. -/
theorem midpoint_mem {a b : Itv} {x y : Int} (ha : a.mem x) (hb : b.mem y) :
    (a.join b).mem ((x + y).ediv 2) := by
  have hx := join_mem_left (b := b) ha
  have hy := join_mem_right (a := a) hb
  obtain ⟨hxl, hxh⟩ := hx
  obtain ⟨hyl, hyh⟩ := hy
  constructor
  · intro l hl
    have := hxl l hl; have := hyl l hl
    change l ≤ (x + y) / 2
    omega
  · intro h hh
    have := hxh h hh; have := hyh h hh
    change (x + y) / 2 ≤ h
    omega

/-! ## Infinite ends, signs and endpoints -/

theorem join_lo_none {i j : Itv} (h : i.lo = none) : (i.join j).lo = none := by
  simp [Itv.join, h]

theorem join_hi_none {i j : Itv} (h : i.hi = none) : (i.join j).hi = none := by
  simp [Itv.join, h]

theorem join_lo_none' {i j : Itv} (h : j.lo = none) : (i.join j).lo = none := by
  simp [Itv.join, h]

theorem join_hi_none' {i j : Itv} (h : j.hi = none) : (i.join j).hi = none := by
  simp [Itv.join, h]

theorem add_lo_none {i j : Itv} (h : i.lo = none) : (i.add j).lo = none := by simp [Itv.add, h]

theorem add_hi_none {i j : Itv} (h : i.hi = none) : (i.add j).hi = none := by simp [Itv.add, h]

theorem neg_lo_none {i : Itv} (h : i.hi = none) : i.neg.lo = none := by simp [Itv.neg, h]

theorem neg_hi_none {i : Itv} (h : i.lo = none) : i.neg.hi = none := by simp [Itv.neg, h]

theorem mul_none {i j : Itv} (h : i.lo = none) : (i.mul j).lo = none ∧ (i.mul j).hi = none := by
  unfold Itv.mul; split
  · simp_all
  · exact ⟨rfl, rfl⟩

/-- An interval with an infinite end on both sides contains 0. -/
theorem has_zero_of_none {i : Itv} (h1 : i.lo = none) (h2 : i.hi = none) : i.has 0 = true := by
  obtain ⟨lo, hi⟩ := i
  simp at h1 h2; subst h1; subst h2
  rfl

/-- A divisor interval without 0 that holds a value has one sign. -/
theorem one_sign {i : Itv} {y y0 z : Int} (hn : i.has 0 = false) (hm : i.mem y)
    (h1 : i.lo = some y0) (h2 : i.hi = some z) : 0 < y0 ∨ z < 0 := by
  obtain ⟨lo, hi⟩ := i
  obtain ⟨hl, hh⟩ := hm
  simp only at h1 h2; subst h1; subst h2
  have := hl y0 rfl; have := hh z rfl
  simp only [Itv.has, Itv.meet, Itv.pt, Itv.isEmpty, Bool.not_eq_false', decide_eq_true_eq] at hn
  omega

theorem mem_lo {i : Itv} {x l : Int} (hm : i.mem x) (h : i.lo = some l) : l ≤ x := hm.1 l h

theorem mem_hi {i : Itv} {x h : Int} (hm : i.mem x) (hh : i.hi = some h) : x ≤ h := hm.2 h hh

end Core.Proof.Itv

/-! ## Powers (`Prim.pow`, R-00-REALPOW-1) -/

namespace Core.Proof.Itv

theorem ipow_mono {a b : Int} (ha : 0 ≤ a) (h : a ≤ b) : ∀ n : Nat, a ^ n ≤ b ^ n
  | 0 => by simp
  | k + 1 => by
      rw [Int.pow_succ, Int.pow_succ]
      exact Int.mul_le_mul (ipow_mono ha h k) h ha (Int.pow_nonneg (by omega))

theorem ipow_even_nonneg (x : Int) : ∀ k : Nat, 0 ≤ x ^ (2 * k)
  | 0 => by simp
  | k + 1 => by
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, Int.pow_succ, Int.pow_succ, Int.mul_assoc]
      refine Int.mul_nonneg (ipow_even_nonneg x k) ?_
      rcases Int.le_total 0 x with hx | hx
      · exact Int.mul_nonneg hx hx
      · rw [← Int.neg_mul_neg]; exact Int.mul_nonneg (by omega) (by omega)

theorem ipow_mag {x : Int} {m : Nat} (h : x.natAbs ≤ m) (n : Nat) :
    -((m ^ n : Nat) : Int) ≤ x ^ n ∧ x ^ n ≤ ((m ^ n : Nat) : Int) := by
  have h1 : (x ^ n).natAbs ≤ m ^ n := by rw [Int.natAbs_pow]; exact Nat.pow_le_pow_left h n
  omega

theorem pow_bounds {l h x : Int} (n : Nat) (h1 : l ≤ x) (h2 : x ≤ h) :
    powLo n l h ≤ x ^ n ∧ x ^ n ≤ powHi n l h := by
  unfold powLo powHi
  by_cases hl : 0 ≤ l
  · simp only [hl, ite_true]
    exact ⟨ipow_mono hl h1 n, ipow_mono (by omega) h2 n⟩
  · simp only [hl, ite_false]
    have hm : x.natAbs ≤ max l.natAbs h.natAbs := by omega
    have := ipow_mag hm n
    refine ⟨?_, this.2⟩
    split
    · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
      exact ipow_even_nonneg x k
    · exact this.1

theorem powN_mem {a : Itv} {x : Int} (n : Nat) (ha : a.mem x) : (a.powN n).mem (x ^ n) := by
  unfold powN
  split
  · rename_i l h hl hh
    have := pow_bounds n (ha.1 l hl) (ha.2 h hh)
    simp [mem, range]; omega
  · simp [mem, top]

end Core.Proof.Itv
