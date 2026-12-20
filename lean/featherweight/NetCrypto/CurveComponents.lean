import NetCrypto.Kronecker
/-!
# Identities modulo three short Weierstrass equations

An expression `e` over `x1 y1 x2 y2 x3 y3 b` (variables 0-6) is split into
eight components by the parity of its degree in `y1`, `y2`, `y3`
(`ycomp`): component `m` is a polynomial in `x1 x2 x3 b` (variables 0-3)
and stands for the monomial `y1^m0 y2^m1 y3^m2`. Products use
`y_j^2 = f(x_j)` with `f(x) = x^3 - 3x + b`, the P-256 curve with `a = -3`
(`fPE`); products with a factor whose coefficient bound is zero are
omitted, as they denote zero.

`ycomp_denote`: on points of the curve, `e` equals the sum of its components
times their monomials. `ycheck_sound`: when every component passes the
Kronecker check, `e` is zero on every triple of curve points, in every
commutative ring.
-/
namespace NetCrypto.CurveComponents
open Lean.Grind NetCrypto.Kronecker

noncomputable section

/-- `f(x_j) = x_j^3 - 3 x_j + b` over `x1 x2 x3 b`. -/
def fPE (j : Nat) : PE := .add (.sub (.pow (.var j) 3) (.mul (.num 3) (.var j))) (.var 3)

/-- The product of `f(x_j)` over the bits `j` of `m`. -/
def fMask (m : Nat) : PE :=
  .mul (if m % 2 = 1 then fPE 0 else .num 1)
    (.mul (if m / 2 % 2 = 1 then fPE 1 else .num 1) (if m / 4 % 2 = 1 then fPE 2 else .num 1))

def getC (l : List PE) (m : Nat) : PE := l.getD m (.num 0)

/-- The term of component `m` of a product that pairs `m1` with `m1 xor m`. -/
def pairTerm (A B : List PE) (m m1 : Nat) : PE :=
  .mul (fMask (m1 &&& (m1 ^^^ m))) (.mul (getC A m1) (getC B (m1 ^^^ m)))

def skip (A B : List PE) (m m1 : Nat) : Bool :=
  (Nat.beq (absB (getC A m1)) 0).or (Nat.beq (absB (getC B (m1 ^^^ m))) 0)

def mulStep (A B : List PE) (m : Nat) (acc : PE) (m1 : Nat) : PE :=
  Bool.rec (.add acc (pairTerm A B m m1)) acc (skip A B m m1)

def masks : List Nat := [0, 1, 2, 3, 4, 5, 6, 7]

def mulYc (A B : List PE) (m : Nat) : PE := List.foldl (mulStep A B m) (.num 0) masks

def mulY (A B : List PE) : List PE := masks.map (mulYc A B)

def oneY : List PE := [.num 1, .num 0, .num 0, .num 0, .num 0, .num 0, .num 0, .num 0]

def varY (i : Nat) : List PE := masks.map fun m =>
  if i % 2 = 1 then (if m = 2 ^ (i / 2) then .num 1 else .num 0)
  else (if m = 0 then .var (i / 2) else .num 0)

def ycomp (e : PE) : List PE :=
  PE.rec (motive := fun _ => List PE)
    (fun k => [.num k, .num 0, .num 0, .num 0, .num 0, .num 0, .num 0, .num 0])
    (fun i => varY i)
    (fun _ _ a b => List.zipWith PE.add a b)
    (fun _ _ a b => List.zipWith PE.sub a b)
    (fun _ _ a b => mulY a b)
    (fun _ k a => Nat.rec (motive := fun _ => List PE) oneY (fun _ ih => mulY ih a) k)
    e

/-- All eight components pass the Kronecker check. -/
def ycheck (e : PE) : Bool := (varsBelow 7 e).and ((ycomp e).all (check 4))

end

/-! ### Soundness -/

section sound
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type} [CommRing α]

theorem length_ycomp : ∀ e : PE, (ycomp e).length = 8
  | .num _ => rfl
  | .var _ => rfl
  | .add a b => by
    show (List.zipWith PE.add (ycomp a) (ycomp b)).length = 8
    rw [List.length_zipWith, length_ycomp a, length_ycomp b]; rfl
  | .sub a b => by
    show (List.zipWith PE.sub (ycomp a) (ycomp b)).length = 8
    rw [List.length_zipWith, length_ycomp a, length_ycomp b]; rfl
  | .mul _ _ => rfl
  | .pow _ k => by cases k <;> rfl

theorem absB_zero_denote (xs : List α) : ∀ e : PE, absB e = 0 → e.denote xs = 0
  | .num k, h => by
    have : k = 0 := Int.natAbs_eq_zero.mp h
    subst this; exact Ring.intCast_zero
  | .var _, h => absurd h Nat.one_ne_zero
  | .add a b, h => by
    have h' : absB a + absB b = 0 := h
    simp only [PE.denote]
    rw [absB_zero_denote xs a (by omega), absB_zero_denote xs b (by omega)]; grind
  | .sub a b, h => by
    have h' : absB a + absB b = 0 := h
    simp only [PE.denote]
    rw [absB_zero_denote xs a (by omega), absB_zero_denote xs b (by omega)]; grind
  | .mul a b, h => by
    have h' : absB a * absB b = 0 := h
    simp only [PE.denote]
    rcases Nat.mul_eq_zero.mp h' with z | z
    · rw [absB_zero_denote xs a z]; grind
    · rw [absB_zero_denote xs b z]; grind
  | .pow a k, h => by
    have h' : absB a ^ k = 0 := h
    have z := (Nat.pow_eq_zero.mp h')
    simp only [PE.denote]
    rw [absB_zero_denote xs a z.1]
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [Semiring.pow_succ]; grind

theorem pairTerm_denote (xs : List α) (A B : List PE) (m m1 : Nat) :
    (pairTerm A B m m1).denote xs =
      (fMask (m1 &&& (m1 ^^^ m))).denote xs * ((getC A m1).denote xs * (getC B (m1 ^^^ m)).denote xs) :=
  rfl

theorem mulStep_denote (xs : List α) (A B : List PE) (m : Nat) (acc : PE) (m1 : Nat) :
    (mulStep A B m acc m1).denote xs = acc.denote xs + (pairTerm A B m m1).denote xs := by
  unfold mulStep
  cases hs : skip A B m m1
  · rfl
  · show acc.denote xs = _
    simp only [skip, Bool.or_eq_true] at hs
    rw [pairTerm_denote]
    rcases hs with z | z
    · rw [absB_zero_denote xs _ (Nat.eq_of_beq_eq_true z)]; grind
    · rw [absB_zero_denote xs _ (Nat.eq_of_beq_eq_true z)]; grind

theorem foldl_mulStep (xs : List α) (A B : List PE) (m : Nat) :
    ∀ (l : List Nat) (acc : PE), (List.foldl (mulStep A B m) acc l).denote xs =
      acc.denote xs + (l.map fun m1 => (pairTerm A B m m1).denote xs).foldr (· + ·) 0
  | [], acc => by simp; grind
  | m1 :: l, acc => by
    simp only [List.foldl_cons, List.map_cons, List.foldr_cons]
    rw [foldl_mulStep xs A B m l, mulStep_denote]; grind

variable (x1 y1 x2 y2 x3 y3 b : α)

/-- The monomial `y1^m0 y2^m1 y3^m2`. -/
def ymon (m : Nat) : α :=
  [1, y1, y2, y1 * y2, y3, y1 * y3, y2 * y3, y1 * y2 * y3].getD m 0

/-- Components times their monomials. -/
def ysum (C : List PE) : α :=
  (masks.map fun m => ymon y1 y2 y3 m * (getC C m).denote [x1, x2, x3, b]).foldr (· + ·) 0

theorem fPE_denote (j : Nat) (x : α) (hx : [x1, x2, x3, b].getD j 0 = x) :
    (fPE j).denote [x1, x2, x3, b] = x ^ 3 - 3 * x + b := by
  simp only [fPE, PE.denote, hx, List.getD_cons_succ, List.getD_cons_zero]
  have : Int.cast (R := α) 3 = 3 := Ring.intCast_ofNat 3
  rw [this]

theorem ysum_eq (c0 c1 c2 c3 c4 c5 c6 c7 : PE) :
    ysum x1 y1 x2 y2 x3 y3 b [c0, c1, c2, c3, c4, c5, c6, c7] =
      c0.denote [x1, x2, x3, b] + y1 * c1.denote [x1, x2, x3, b] + y2 * c2.denote [x1, x2, x3, b]
      + y1 * y2 * c3.denote [x1, x2, x3, b] + y3 * c4.denote [x1, x2, x3, b]
      + y1 * y3 * c5.denote [x1, x2, x3, b] + y2 * y3 * c6.denote [x1, x2, x3, b]
      + y1 * y2 * y3 * c7.denote [x1, x2, x3, b] := by
  simp only [ysum, masks, getC, ymon, List.map, List.foldr, List.getD_cons_zero, List.getD_cons_succ]
  grind

theorem ysum_add (A B : List PE) (ha : A.length = 8) (hb : B.length = 8) :
    ysum x1 y1 x2 y2 x3 y3 b (List.zipWith PE.add A B) = ysum x1 y1 x2 y2 x3 y3 b A + ysum x1 y1 x2 y2 x3 y3 b B := by
  match A, B, ha, hb with
  | [a0, a1, a2, a3, a4, a5, a6, a7], [b0, b1, b2, b3, b4, b5, b6, b7], _, _ =>
    simp only [List.zipWith_cons_cons, List.zipWith_nil_left, ysum_eq, PE.denote]
    grind

theorem ysum_sub (A B : List PE) (ha : A.length = 8) (hb : B.length = 8) :
    ysum x1 y1 x2 y2 x3 y3 b (List.zipWith PE.sub A B) = ysum x1 y1 x2 y2 x3 y3 b A - ysum x1 y1 x2 y2 x3 y3 b B := by
  match A, B, ha, hb with
  | [a0, a1, a2, a3, a4, a5, a6, a7], [b0, b1, b2, b3, b4, b5, b6, b7], _, _ =>
    simp only [List.zipWith_cons_cons, List.zipWith_nil_left, ysum_eq, PE.denote]
    grind

theorem one_denote (xs : List α) : (PE.num 1).denote xs = 1 := Ring.intCast_one
theorem zero_denote (xs : List α) : (PE.num 0).denote xs = 0 := Ring.intCast_zero

theorem oneY_sum : ysum x1 y1 x2 y2 x3 y3 b oneY = 1 := by
  simp only [oneY, ysum_eq, one_denote, zero_denote]; grind

variable (h1 : y1 * y1 = x1 ^ 3 - 3 * x1 + b) (h2 : y2 * y2 = x2 ^ 3 - 3 * x2 + b)
  (h3 : y3 * y3 = x3 ^ 3 - 3 * x3 + b)
include h1 h2 h3

theorem fMask_denote (m : Nat) : (fMask m).denote [x1, x2, x3, b] =
    (if m % 2 = 1 then y1 * y1 else 1) * ((if m / 2 % 2 = 1 then y2 * y2 else 1) *
      (if m / 4 % 2 = 1 then y3 * y3 else 1)) := by
  have f0 := fPE_denote x1 x2 x3 b 0 x1 rfl
  have f1 := fPE_denote x1 x2 x3 b 1 x2 rfl
  have f2 := fPE_denote x1 x2 x3 b 2 x3 rfl
  simp only [fMask, PE.denote]
  split <;> split <;> split <;> simp only [f0, f1, f2, one_denote, h1, h2, h3]

theorem ysum_mul (A B : List PE) (ha : A.length = 8) (hb : B.length = 8) :
    ysum x1 y1 x2 y2 x3 y3 b (mulY A B) = ysum x1 y1 x2 y2 x3 y3 b A * ysum x1 y1 x2 y2 x3 y3 b B := by
  match A, B, ha, hb with
  | [a0, a1, a2, a3, a4, a5, a6, a7], [b0, b1, b2, b3, b4, b5, b6, b7], _, _ =>
    have e : mulY [a0, a1, a2, a3, a4, a5, a6, a7] [b0, b1, b2, b3, b4, b5, b6, b7] =
      [mulYc [a0, a1, a2, a3, a4, a5, a6, a7] [b0, b1, b2, b3, b4, b5, b6, b7] 0,
       mulYc [a0, a1, a2, a3, a4, a5, a6, a7] [b0, b1, b2, b3, b4, b5, b6, b7] 1,
       mulYc [a0, a1, a2, a3, a4, a5, a6, a7] [b0, b1, b2, b3, b4, b5, b6, b7] 2,
       mulYc [a0, a1, a2, a3, a4, a5, a6, a7] [b0, b1, b2, b3, b4, b5, b6, b7] 3,
       mulYc [a0, a1, a2, a3, a4, a5, a6, a7] [b0, b1, b2, b3, b4, b5, b6, b7] 4,
       mulYc [a0, a1, a2, a3, a4, a5, a6, a7] [b0, b1, b2, b3, b4, b5, b6, b7] 5,
       mulYc [a0, a1, a2, a3, a4, a5, a6, a7] [b0, b1, b2, b3, b4, b5, b6, b7] 6,
       mulYc [a0, a1, a2, a3, a4, a5, a6, a7] [b0, b1, b2, b3, b4, b5, b6, b7] 7] := rfl
    rw [e, ysum_eq, ysum_eq, ysum_eq]
    simp only [mulYc, foldl_mulStep, masks, List.map, List.foldr, pairTerm_denote,
      fMask_denote x1 y1 x2 y2 x3 y3 b h1 h2 h3, zero_denote]
    simp only [Nat.reduceXor, Nat.reduceAnd, Nat.reduceMod, Nat.reduceDiv, getC,
      List.getD_cons_zero, List.getD_cons_succ]
    simp only [Nat.zero_div, Nat.one_mod, ite_true, ite_false]
    simp (config := { decide := true }) only [ite_true, ite_false]
    generalize a0.denote [x1, x2, x3, b] = c0
    generalize a1.denote [x1, x2, x3, b] = c1
    generalize a2.denote [x1, x2, x3, b] = c2
    generalize a3.denote [x1, x2, x3, b] = c3
    generalize a4.denote [x1, x2, x3, b] = c4
    generalize a5.denote [x1, x2, x3, b] = c5
    generalize a6.denote [x1, x2, x3, b] = c6
    generalize a7.denote [x1, x2, x3, b] = c7
    generalize b0.denote [x1, x2, x3, b] = d0
    generalize b1.denote [x1, x2, x3, b] = d1
    generalize b2.denote [x1, x2, x3, b] = d2
    generalize b3.denote [x1, x2, x3, b] = d3
    generalize b4.denote [x1, x2, x3, b] = d4
    generalize b5.denote [x1, x2, x3, b] = d5
    generalize b6.denote [x1, x2, x3, b] = d6
    generalize b7.denote [x1, x2, x3, b] = d7
    clear h1 h2 h3
    grind

theorem ycomp_denote : ∀ e : PE, varsBelow 7 e = true →
    e.denote [x1, y1, x2, y2, x3, y3, b] = ysum x1 y1 x2 y2 x3 y3 b (ycomp e)
  | .num k, _ => by
    show _ = ysum x1 y1 x2 y2 x3 y3 b [.num k, .num 0, .num 0, .num 0, .num 0, .num 0, .num 0, .num 0]
    simp only [ysum_eq, zero_denote, PE.denote]; grind
  | .var i, h => by
    have hi : i < 7 := Nat.blt_eq.mp h
    show _ = ysum x1 y1 x2 y2 x3 y3 b (varY i)
    match i, hi with
    | 0, _ => rw [show varY 0 = [.var 0, .num 0, .num 0, .num 0, .num 0, .num 0, .num 0, .num 0] from rfl,
        ysum_eq]; simp only [zero_denote, PE.denote, List.getD_cons_succ, List.getD_cons_zero]; grind
    | 1, _ => rw [show varY 1 = [.num 0, .num 1, .num 0, .num 0, .num 0, .num 0, .num 0, .num 0] from rfl,
        ysum_eq]; simp only [zero_denote, one_denote, PE.denote, List.getD_cons_succ, List.getD_cons_zero]; grind
    | 2, _ => rw [show varY 2 = [.var 1, .num 0, .num 0, .num 0, .num 0, .num 0, .num 0, .num 0] from rfl,
        ysum_eq]; simp only [zero_denote, PE.denote, List.getD_cons_succ, List.getD_cons_zero]; grind
    | 3, _ => rw [show varY 3 = [.num 0, .num 0, .num 1, .num 0, .num 0, .num 0, .num 0, .num 0] from rfl,
        ysum_eq]; simp only [zero_denote, one_denote, PE.denote, List.getD_cons_succ, List.getD_cons_zero]; grind
    | 4, _ => rw [show varY 4 = [.var 2, .num 0, .num 0, .num 0, .num 0, .num 0, .num 0, .num 0] from rfl,
        ysum_eq]; simp only [zero_denote, PE.denote, List.getD_cons_succ, List.getD_cons_zero]; grind
    | 5, _ => rw [show varY 5 = [.num 0, .num 0, .num 0, .num 0, .num 1, .num 0, .num 0, .num 0] from rfl,
        ysum_eq]; simp only [zero_denote, one_denote, PE.denote, List.getD_cons_succ, List.getD_cons_zero]; grind
    | 6, _ => rw [show varY 6 = [.var 3, .num 0, .num 0, .num 0, .num 0, .num 0, .num 0, .num 0] from rfl,
        ysum_eq]; simp only [zero_denote, PE.denote, List.getD_cons_succ, List.getD_cons_zero]; grind
  | .add a c, h => by
    have h' : varsBelow 7 a = true ∧ varsBelow 7 c = true := by simpa [varsBelow, Bool.and_eq_true] using h
    show _ = ysum x1 y1 x2 y2 x3 y3 b (List.zipWith PE.add (ycomp a) (ycomp c))
    rw [ysum_add _ _ _ _ _ _ _ _ _ (length_ycomp a) (length_ycomp c), ← ycomp_denote a h'.1,
      ← ycomp_denote c h'.2]; rfl
  | .sub a c, h => by
    have h' : varsBelow 7 a = true ∧ varsBelow 7 c = true := by simpa [varsBelow, Bool.and_eq_true] using h
    show _ = ysum x1 y1 x2 y2 x3 y3 b (List.zipWith PE.sub (ycomp a) (ycomp c))
    rw [ysum_sub _ _ _ _ _ _ _ _ _ (length_ycomp a) (length_ycomp c), ← ycomp_denote a h'.1,
      ← ycomp_denote c h'.2]; rfl
  | .mul a c, h => by
    have h' : varsBelow 7 a = true ∧ varsBelow 7 c = true := by simpa [varsBelow, Bool.and_eq_true] using h
    show _ = ysum x1 y1 x2 y2 x3 y3 b (mulY (ycomp a) (ycomp c))
    rw [ysum_mul _ _ _ _ _ _ _ h1 h2 h3 _ _ (length_ycomp a) (length_ycomp c), ← ycomp_denote a h'.1,
      ← ycomp_denote c h'.2]; rfl
  | .pow a k, h => by
    have h' : varsBelow 7 a = true := h
    show _ = ysum x1 y1 x2 y2 x3 y3 b (Nat.rec (motive := fun _ => List PE) oneY (fun _ ih => mulY ih (ycomp a)) k)
    induction k with
    | zero =>
      show _ ^ 0 = ysum x1 y1 x2 y2 x3 y3 b oneY
      rw [oneY_sum, Semiring.pow_zero]
    | succ k ih =>
      have len : (Nat.rec (motive := fun _ => List PE) oneY (fun _ ih => mulY ih (ycomp a)) k).length = 8 := by
        cases k <;> rfl
      show _ ^ (k + 1) = ysum x1 y1 x2 y2 x3 y3 b
        (mulY (Nat.rec (motive := fun _ => List PE) oneY (fun _ ih => mulY ih (ycomp a)) k) (ycomp a))
      rw [ysum_mul _ _ _ _ _ _ _ h1 h2 h3 _ _ len (length_ycomp a), ← ih h, ← ycomp_denote a h',
        Semiring.pow_succ]; rfl

/-- A passing `ycheck` proves `e = 0` on three curve points, in every commutative ring. -/
theorem ycheck_sound {e : PE} (hc : ycheck e = true) :
    e.denote [x1, y1, x2, y2, x3, y3, b] = 0 := by
  simp only [ycheck, Bool.and_eq_true, List.all_eq_true] at hc
  rw [ycomp_denote x1 y1 x2 y2 x3 y3 b h1 h2 h3 e hc.1]
  have z : ∀ c ∈ ycomp e, c.denote [x1, x2, x3, b] = 0 := fun c m => check_sound (hc.2 c m) _
  have len := length_ycomp e
  match ycomp e, len, z with
  | [c0, c1, c2, c3, c4, c5, c6, c7], _, z =>
    rw [ysum_eq]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at z
    rw [z.1, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2.1, z.2.2.2.2.2.2.1, z.2.2.2.2.2.2.2]
    grind

end sound

end NetCrypto.CurveComponents
