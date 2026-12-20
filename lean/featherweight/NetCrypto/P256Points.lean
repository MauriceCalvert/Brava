import Lean

/-!
Point arithmetic of `standard_source/NetP256/net_p256.brava`.

`double` and `add` transcribe `double_point` and `add_points` over an
abstract field. A Jacobian triple `(X, Y, Z)` with `Z ≠ 0` stands for the
affine point `(X / Z^2, Y / Z^3)`, and any triple with `Z = 0` stands for
the point at infinity. The theorems show that the transcribed
straight-line formulas, together with the flag selections of
`add_points`, give the affine chord-and-tangent sum for the short
Weierstrass curve with `a = -3`, including both inputs at infinity,
equal inputs, and inverse inputs.
-/
namespace NetCrypto.P256Points

open Lean.Grind

variable {F : Type} [Field F]

structure Jacobian (F : Type) where
  x : F
  y : F
  z : F

/-- `twice` and `square` of `net_p256.brava`. -/
def twice (a : F) : F := a + a
def square (a : F) : F := a * a

/-- `double_point`, line for line. -/
def double (p : Jacobian F) : Jacobian F :=
  let zz := square p.z
  let yy := square p.y
  let xy := p.x * yy
  let crossed := (p.x - zz) * (p.x + zz)
  let triple := twice crossed + crossed
  let fourXy := twice (twice xy)
  let nextX := square triple - twice fourXy
  let nextZ := (square (p.y + p.z) - yy) - zz
  let yyyy := square yy
  let nextY := triple * (fourXy - nextX) - twice (twice (twice yyyy))
  ⟨nextX, nextY, nextZ⟩

/-- The `ordinary` result of `add_points` before any selection. -/
def addOrdinary (l r : Jacobian F) : Jacobian F :=
  let leftZz := square l.z
  let rightZz := square r.z
  let leftX := l.x * rightZz
  let rightX := r.x * leftZz
  let leftY := l.y * (r.z * rightZz)
  let rightY := r.y * (l.z * leftZz)
  let difference := rightX - leftX
  let fourSquared := square (twice difference)
  let cubed := difference * fourSquared
  let rise := twice (rightY - leftY)
  let shifted := leftX * fourSquared
  let nextX := (square rise - cubed) - twice shifted
  let nextY := rise * (shifted - nextX) - twice (leftY * cubed)
  let zSquare := square (l.z + r.z)
  let zDiff := (zSquare - leftZz) - rightZz
  let nextZ := zDiff * difference
  ⟨nextX, nextY, nextZ⟩

/-- The two quantities `add_points` tests with `zero_mask`. -/
def addDifference (l r : Jacobian F) : F := r.x * square l.z - l.x * square r.z
def addRise (l r : Jacobian F) : F :=
  twice (r.y * (l.z * square l.z) - l.y * (r.z * square r.z))

/-- `choose_point`: the right operand when the flag is set. -/
def choose (l r : Jacobian F) (flag : Bool) : Jacobian F := if flag then r else l

/-- `add_points` with its three selections. `zero_mask` reports whether
a canonical residue is zero; the word-level property is proved in
`P256Words.zeroMask_eq`. -/
def add [DecidableEq F] (l r : Jacobian F) : Jacobian F :=
  let equal := decide (addDifference l r = 0) && decide (addRise l r = 0)
  let combined := choose (addOrdinary l r) (double l) equal
  let combined := choose combined l (decide (r.z = 0))
  choose combined r (decide (l.z = 0))

/-! ### The affine specification -/

/-- Affine points of the curve together with the point at infinity. -/
abbrev Point (F : Type) := Option (F × F)

/-- The chord-and-tangent sum for `y^2 = x^3 - 3x + b`. The point at
infinity is the identity. Equal x-coordinates with distinct y-coordinates
give infinity. A point with a zero y-coordinate is its own inverse. -/
def addSpec [DecidableEq F] : Point F → Point F → Point F
  | none, q => q
  | p, none => p
  | some (x1, y1), some (x2, y2) =>
    if x1 = x2 then
      if y1 = y2 ∧ y1 ≠ 0 then
        let slope := (3 * x1 * x1 - 3) / (2 * y1)
        let x3 := slope * slope - 2 * x1
        some (x3, slope * (x1 - x3) - y1)
      else none
    else
      let slope := (y2 - y1) / (x2 - x1)
      let x3 := slope * slope - x1 - x2
      some (x3, slope * (x1 - x3) - y1)

/-- A Jacobian triple represents an affine point. -/
def Represents (p : Jacobian F) : Point F → Prop
  | none => p.z = 0
  | some (x, y) => p.z ≠ 0 ∧ p.x = x * p.z ^ 2 ∧ p.y = y * p.z ^ 3

/-! ### Field facts -/

theorem mul_ne_zero' {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  have : a⁻¹ * (a * b) * b⁻¹ = 1 := by
    rw [← Semiring.mul_assoc, Field.inv_mul_cancel ha, Semiring.one_mul, Field.mul_inv_cancel hb]
  rw [h, Semiring.mul_zero, Semiring.zero_mul] at this
  exact Field.zero_ne_one this

theorem pow_ne_zero' {a : F} (ha : a ≠ 0) : ∀ n : Nat, a ^ n ≠ 0
  | 0 => by rw [Semiring.pow_zero]; exact Field.zero_ne_one.symm
  | n + 1 => by rw [Semiring.pow_succ]; exact mul_ne_zero' (pow_ne_zero' ha n) ha

theorem eq_of_sub_eq_zero' {a b : F} (h : a - b = 0) : a = b := by grind

/-! ### Formula identities -/

/-- Doubling, for a finite input. `slope * (2y) = 3x^2 - 3` is the
tangent slope with `a = -3`. -/
theorem double_formula (x y z slope : F)
    (tangent : slope * (2 * y) = 3 * x * x - 3) :
    let d := double ⟨x * z ^ 2, y * z ^ 3, z⟩
    d.z = 2 * y * z ^ 4 ∧
    d.x = (slope * slope - 2 * x) * d.z ^ 2 ∧
    d.y = (slope * (x - (slope * slope - 2 * x)) - y) * d.z ^ 3 := by
  simp only [double, twice, square]
  refine ⟨by grind, by grind, by grind⟩

/-- Doubling a triple at infinity stays at infinity. -/
theorem double_infinity (p : Jacobian F) (h : p.z = 0) : (double p).z = 0 := by
  simp only [double, twice, square]; rw [h]; grind

/-- Addition of finite inputs with distinct x-coordinates. -/
theorem addOrdinary_formula (x1 y1 z1 x2 y2 z2 slope : F)
    (chord : slope * (x2 - x1) = y2 - y1) :
    let s := addOrdinary ⟨x1 * z1 ^ 2, y1 * z1 ^ 3, z1⟩ ⟨x2 * z2 ^ 2, y2 * z2 ^ 3, z2⟩
    s.z = 2 * z1 ^ 3 * z2 ^ 3 * (x2 - x1) ∧
    s.x = (slope * slope - x1 - x2) * s.z ^ 2 ∧
    s.y = (slope * (x1 - (slope * slope - x1 - x2)) - y1) * s.z ^ 3 := by
  simp only [addOrdinary, twice, square]
  refine ⟨by grind, by grind, by grind⟩

theorem addDifference_eq (x1 y1 z1 x2 y2 z2 : F) :
    addDifference ⟨x1 * z1 ^ 2, y1 * z1 ^ 3, z1⟩ ⟨x2 * z2 ^ 2, y2 * z2 ^ 3, z2⟩ =
      z1 ^ 2 * z2 ^ 2 * (x2 - x1) := by
  simp only [addDifference, square]; grind

theorem addRise_eq (x1 y1 z1 x2 y2 z2 : F) :
    addRise ⟨x1 * z1 ^ 2, y1 * z1 ^ 3, z1⟩ ⟨x2 * z2 ^ 2, y2 * z2 ^ 3, z2⟩ =
      2 * z1 ^ 3 * z2 ^ 3 * (y2 - y1) := by
  simp only [addRise, twice, square]; grind

/-! ### `add_points` refines the affine sum -/

theorem div_mul_cancel' {a b : F} (hb : b ≠ 0) : a / b * b = a := by
  rw [Field.div_eq_mul_inv, Semiring.mul_assoc, Field.inv_mul_cancel hb, Semiring.mul_one]

theorem two_mul_ne_zero {a : F} (two : (2 : F) ≠ 0) (ha : a ≠ 0) : 2 * a ≠ 0 :=
  mul_ne_zero' two ha

/-- Every case of `add_points`: either input at infinity, equal inputs,
inverse inputs, a point of order two, and distinct x-coordinates. The
field needs characteristic other than two. -/
theorem add_represents [DecidableEq F] (two : (2 : F) ≠ 0)
    (l r : Jacobian F) (p q : Point F) (hl : Represents l p) (hr : Represents r q) :
    Represents (add l r) (addSpec p q) := by
  cases p with
  | none =>
    simp only [Represents] at hl
    simp [add, choose, hl, addSpec]
    exact hr
  | some a =>
    obtain ⟨x1, y1⟩ := a
    obtain ⟨z1ne, hx1, hy1⟩ := hl
    cases q with
    | none =>
      simp only [Represents] at hr
      simp [add, choose, hr, z1ne, addSpec]
      exact ⟨z1ne, hx1, hy1⟩
    | some b =>
      obtain ⟨x2, y2⟩ := b
      obtain ⟨z2ne, hx2, hy2⟩ := hr
      obtain ⟨X1, Y1, z1⟩ := l
      obtain ⟨X2, Y2, z2⟩ := r
      simp only at z1ne z2ne hx1 hy1 hx2 hy2
      subst hx1 hy1 hx2 hy2
      have zz : z1 ^ 2 * z2 ^ 2 ≠ 0 := mul_ne_zero' (pow_ne_zero' z1ne 2) (pow_ne_zero' z2ne 2)
      have zzz : 2 * z1 ^ 3 * z2 ^ 3 ≠ 0 := by
        have := mul_ne_zero' (two_mul_ne_zero two (pow_ne_zero' z1ne 3)) (pow_ne_zero' z2ne 3)
        grind
      have hd := addDifference_eq x1 y1 z1 x2 y2 z2
      have hr' := addRise_eq x1 y1 z1 x2 y2 z2
      by_cases sx : x1 = x2
      · subst sx
        by_cases sy : y1 = y2
        · -- equal inputs: the doubled left input
          subst sy
          have dz : addDifference (⟨x1 * z1 ^ 2, y1 * z1 ^ 3, z1⟩ : Jacobian F)
              ⟨x1 * z2 ^ 2, y1 * z2 ^ 3, z2⟩ = 0 := by rw [hd]; grind
          have rz : addRise (⟨x1 * z1 ^ 2, y1 * z1 ^ 3, z1⟩ : Jacobian F)
              ⟨x1 * z2 ^ 2, y1 * z2 ^ 3, z2⟩ = 0 := by rw [hr']; grind
          simp only [add, choose, dz, rz, z1ne, z2ne, decide_true, decide_false,
            Bool.and_self, ite_true, Bool.false_eq_true, ite_false, addSpec]
          by_cases y0 : y1 = 0
          · simp only [y0, ne_eq, not_true_eq_false, and_false, ite_false, true_and, ite_true,
              Represents]
            simp only [double, twice, square]
            grind
          · have twoy : 2 * y1 ≠ 0 := two_mul_ne_zero two y0
            have tangent : (3 * x1 * x1 - 3) / (2 * y1) * (2 * y1) = 3 * x1 * x1 - 3 :=
              div_mul_cancel' twoy
            obtain ⟨hz, hx, hy⟩ := double_formula x1 y1 z1 _ tangent
            simp only [y0, ne_eq, not_false_eq_true, and_self, ite_true, Represents]
            refine ⟨?_, ?_, ?_⟩
            · rw [hz]
              have := mul_ne_zero' twoy (pow_ne_zero' z1ne 4)
              grind
            · exact hx
            · exact hy
        · -- inverse inputs: the ordinary sum has a zero z-coordinate
          have rnz : addRise (⟨x1 * z1 ^ 2, y1 * z1 ^ 3, z1⟩ : Jacobian F)
              ⟨x1 * z2 ^ 2, y2 * z2 ^ 3, z2⟩ ≠ 0 := by
            rw [hr']
            intro h
            have hy : y2 - y1 ≠ 0 := fun e => sy (eq_of_sub_eq_zero' e).symm
            exact mul_ne_zero' zzz hy h
          simp only [add, choose, rnz, z1ne, z2ne, decide_false, Bool.and_false,
            Bool.false_eq_true, ite_false, addSpec, sy, false_and, ite_true, Represents]
          simp only [addOrdinary, twice, square]
          grind
      · -- distinct x-coordinates: the chord
        have dnz : addDifference (⟨x1 * z1 ^ 2, y1 * z1 ^ 3, z1⟩ : Jacobian F)
            ⟨x2 * z2 ^ 2, y2 * z2 ^ 3, z2⟩ ≠ 0 := by
          rw [hd]
          intro h
          have hx : x2 - x1 ≠ 0 := fun e => sx (eq_of_sub_eq_zero' e).symm
          exact mul_ne_zero' zz hx h
        have xnz : x2 - x1 ≠ 0 := fun e => sx (eq_of_sub_eq_zero' e).symm
        have chord : (y2 - y1) / (x2 - x1) * (x2 - x1) = y2 - y1 := div_mul_cancel' xnz
        obtain ⟨hz, hx, hy⟩ := addOrdinary_formula x1 y1 z1 x2 y2 z2 _ chord
        simp only [add, choose, dnz, z1ne, z2ne, decide_false, Bool.false_and,
          Bool.false_eq_true, ite_false, addSpec, sx, Represents]
        refine ⟨?_, hx, hy⟩
        rw [hz]
        exact mul_ne_zero' zzz xnz

/-- Doubling refines the affine sum of a point with itself. -/
theorem double_represents [DecidableEq F] (two : (2 : F) ≠ 0)
    (l : Jacobian F) (p : Point F) (hl : Represents l p) :
    Represents (double l) (addSpec p p) := by
  cases p with
  | none =>
    simp only [Represents] at hl
    exact double_infinity l hl
  | some a =>
    obtain ⟨x1, y1⟩ := a
    obtain ⟨z1ne, hx1, hy1⟩ := hl
    obtain ⟨X1, Y1, z1⟩ := l
    simp only at z1ne hx1 hy1
    subst hx1 hy1
    simp only [addSpec, ite_true, true_and]
    by_cases y0 : y1 = 0
    · simp only [y0, ne_eq, not_true_eq_false, ite_false, Represents]
      simp only [double, twice, square]
      grind
    · have twoy : 2 * y1 ≠ 0 := two_mul_ne_zero two y0
      have tangent : (3 * x1 * x1 - 3) / (2 * y1) * (2 * y1) = 3 * x1 * x1 - 3 :=
        div_mul_cancel' twoy
      obtain ⟨hz, hx, hy⟩ := double_formula x1 y1 z1 _ tangent
      simp only [y0, ne_eq, not_false_eq_true, ite_true, Represents]
      refine ⟨?_, hx, hy⟩
      rw [hz]
      have := mul_ne_zero' twoy (pow_ne_zero' z1ne 4)
      grind

/-- `choose_point` keeps representation. -/
theorem choose_represents (l r : Jacobian F) (p q : Point F) (flag : Bool)
    (hl : Represents l p) (hr : Represents r q) :
    Represents (choose l r flag) (if flag then q else p) := by
  cases flag <;> simp [choose] <;> assumption

end NetCrypto.P256Points
