import Lean

/-!
Polynomial identities for the X25519 step in RFC 7748 §5. The identities
are stated over a commutative ring so they also apply to prime residues.
-/
namespace NetCrypto.X25519Montgomery

open Lean.Grind

variable {R : Type} [CommRing R]

def curveA : Nat := 486662

def a24 : Nat := 121665

theorem curveConstant : 4 * a24 + 2 = curveA := by decide

/-- X/Z doubling as used by the X25519 step. -/
def double (factor x z : R) : R × R :=
  let aa := (x + z)^2
  let bb := (x - z)^2
  let gap := aa - bb
  (aa * bb, gap * (aa + factor * gap))

/-- Differential addition with the affine x-coordinate of the difference. -/
def differentialAdd (difference x z y w : R) : R × R :=
  let diagonal := (y - w) * (x + z)
  let opposite := (y + w) * (x - z)
  ((diagonal + opposite)^2, difference * (diagonal - opposite)^2)

theorem double_polynomial (factor x z : R) :
    double factor x z =
      ((x^2 - z^2)^2, 4 * x * z * (x^2 + (4 * factor + 2) * x * z + z^2)) := by
  unfold double
  apply Prod.ext <;> dsimp <;> grind

theorem add_polynomial (difference x z y w : R) :
    differentialAdd difference x z y w =
      (4 * (x * y - z * w)^2, difference * (4 * (x * w - z * y)^2)) := by
  unfold differentialAdd
  apply Prod.ext <;> dsimp <;> grind

/-- The two point inputs can be exchanged without changing the differential sum. -/
theorem differentialAdd_comm (difference x z y w : R) :
    differentialAdd difference x z y w = differentialAdd difference y w x z := by
  rw [add_polynomial, add_polynomial]
  apply Prod.ext <;> dsimp <;> grind

def rhs (a x : R) : R := x^3 + a * x^2 + x

/-- The affine tangent numerator after clearing the squared denominator.
    The curve equation substitutes for the square of the y-coordinate. -/
theorem tangent_identity (a x y : R) (onCurve : y^2 = rhs a x) :
    (3 * x^2 + 2 * a * x + 1)^2 - (a + 2 * x) * (4 * y^2) = (x^2 - 1)^2 := by
  rw [onCurve]
  unfold rhs
  grind

/-- The product of the two affine secant numerators after clearing denominators. -/
theorem secant_product (a x y v w : R) (onLeft : v^2 = rhs a x) (onRight : w^2 = rhs a y) :
    let d := (x - y)^2
    let t := (a + x + y) * d
    ((v + w)^2 - t) * ((v - w)^2 - t) = (x * y - 1)^2 * d := by
  intro d t
  calc
    _ = (v^2 + w^2 - t)^2 - 4 * v^2 * w^2 := by grind
    _ = _ := by
      rw [onLeft, onRight]
      dsimp [t, d, rhs]
      grind

/-- Doubling at an affine input gives the tangent numerator and denominator.
    This equality is about projective coordinates and requires no division. -/
theorem affineDouble (factor x y : R) (onCurve : y^2 = rhs (4 * factor + 2) x) :
    double factor x 1 =
      ((3 * x^2 + 2 * (4 * factor + 2) * x + 1)^2 -
        (4 * factor + 2 + 2 * x) * (4 * y^2), 4 * y^2) := by
  rw [double_polynomial, tangent_identity _ _ _ onCurve, onCurve]
  unfold rhs
  apply Prod.ext <;> dsimp <;> grind

/-- Cross multiplication connects the differential output to the affine sum.
    The assumption supplies the affine difference with its denominator cleared. -/
theorem affineDifferentialAdd (a x y v w difference : R)
    (onLeft : v^2 = rhs a x) (onRight : w^2 = rhs a y)
    (differenceEq : difference * (x - y)^2 = (v + w)^2 - (a + x + y) * (x - y)^2) :
    let sumNumerator := (v - w)^2 - (a + x + y) * (x - y)^2
    let output := differentialAdd difference x 1 y 1
    sumNumerator * output.2 = output.1 * (x - y)^2 := by
  intro sumNumerator output
  have outputEq : output =
      (4 * (x * y - 1)^2, 4 * (difference * (x - y)^2)) := by
    unfold output
    rw [add_polynomial]
    apply Prod.ext <;> dsimp <;> grind
  rw [outputEq]
  dsimp only
  rw [differenceEq]
  have h := secant_product a x y v w onLeft onRight
  dsimp only at h
  change ((v - w)^2 - (a + x + y) * (x - y)^2) *
    (4 * ((v + w)^2 - (a + x + y) * (x - y)^2)) =
    4 * (x * y - 1)^2 * (x - y)^2
  calc
    _ = 4 * (((v + w)^2 - (a + x + y) * (x - y)^2) *
      ((v - w)^2 - (a + x + y) * (x - y)^2)) := by grind
    _ = _ := by rw [h]; grind

/-- Scaling the projective input multiplies both doubling coordinates
    by the fourth power of the scale. -/
theorem double_scale (factor x z scale : R) :
    let original := double factor x z
    double factor (scale * x) (scale * z) =
      (scale^4 * original.1, scale^4 * original.2) := by
  simp only [double_polynomial]
  apply Prod.ext <;> dsimp <;> grind

/-- Independent scales on the two inputs preserve the differential sum's
    projective ratio whenever those scales are invertible. -/
theorem differentialAdd_scale (difference x z y w leftScale rightScale : R) :
    let original := differentialAdd difference x z y w
    let scale := (leftScale * rightScale)^2
    differentialAdd difference (leftScale * x) (leftScale * z)
        (rightScale * y) (rightScale * w) =
      (scale * original.1, scale * original.2) := by
  simp only [add_polynomial]
  apply Prod.ext <;> dsimp <;> grind

/-- info: 'NetCrypto.X25519Montgomery.affineDouble' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms affineDouble

/-- info: 'NetCrypto.X25519Montgomery.affineDifferentialAdd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms affineDifferentialAdd

/-- info: 'NetCrypto.X25519Montgomery.differentialAdd_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms differentialAdd_comm

/-- info: 'NetCrypto.X25519Montgomery.double_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms double_scale

/-- info: 'NetCrypto.X25519Montgomery.differentialAdd_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms differentialAdd_scale


end NetCrypto.X25519Montgomery
