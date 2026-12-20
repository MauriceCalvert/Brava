import NetCrypto.Ed25519Impl
import NetCrypto.Ed25519GroupCerts

/-!
# The twisted Edwards group law for Ed25519, and RFC 8032 §5.1.7

The curve is `-x^2 + y^2 = 1 + d x^2 y^2` over `GF(p)`, `p = 2^255 - 19`
prime (`Ed25519Certificates.prime_p`), with `d` not a square
(`nonsquare`) and `-1` a square (`sqrt(-1)`, `Ed25519Spec.sqrtM1_sq`).

* `den_ne`: the addition law is complete: `1 ± d x1 x2 y1 y2 ≠ 0` for any
  two curve points (Bernstein-Lange: a square `-1` and a non-square `d`).
* `onC_aadd`: the affine sum of curve points is on the curve.
* `medial`: `(P + Q) + (P + Q) = (P + P) + (Q + Q)`, so doubling is a
  homomorphism. The closure and medial identities are ring identities in
  the curve ideal, checked by the kernel (`Ed25519GroupCerts`).
* `add_scale`, `rep_add`: §5.1.4 / §6 `point_add` on extended coordinates
  `(X, Y, Z, T)` represents the affine sum (`Rep`: `X = l x`, `Y = l y`,
  `Z = l`, `T = l x y`, `l ≠ 0`).
* `aMul_a8`: `[k]([8]P) = [8]([k]P)` for the §6 double-and-add loop,
  from the medial law; associativity is not needed.
* `pointMul_eight`: §6 `point_mul(8, X)` and three doublings are the same
  projective point.
* `verifyEd25519_rfc`: `verify_ed25519` accepts exactly when RFC 8032
  §5.1.7 accepts, the message has at most `2^32 - 64` octets, and neither
  `A` nor `R` has small order. No hypothesis.
* `publicKeyValid_eq`: `ed25519_public_key_valid` accepts exactly the
  keys that decode to a point of more than small order.
-/
namespace NetCrypto.Ed25519Group
open NetCrypto.Ed25519Impl NetCrypto.Field25519Impl
open NetCrypto.Ed25519GroupCerts (FP FP.of FP.add curveE curveF closure_cert medial_x_cert medial_y_cert)
open Ed25519Spec (Point pointAdd pointMul pointMulAux pointEqual mul8 double)

local notation "dd" => Ed25519Spec.d

/-! ### Ring lemmas (any commutative ring) -/

section Generic
variable {α : Type} [Lean.Grind.CommRing α]

theorem g_m (d x y : α) (h : curveE d x y = 0) (m : 1 - d * x ^ 2 = 0) : d = -1 := by
  unfold curveE at h; grind

theorem g_key (σ e x1 y1 x2 y2 d : α) (hσ : σ * σ = -1) (he : e = d * x1 * x2 * y1 * y2)
    (he2 : e * e = 1) (h1 : curveE d x1 y1 = 0) (h2 : curveE d x2 y2 = 0) :
    (σ * x1 + e * y1) * (σ * x1 + e * y1) = d * ((x1 * y1 * (σ * x2 + y2)) * (x1 * y1 * (σ * x2 + y2))) := by
  unfold curveE at h1 h2
  subst he
  grind

theorem g_zero (A B : α) : (0 : α) * A + 0 * B = 0 := by grind

theorem g_den (d x y : α) : 1 + d * 0 * x * 1 * y = 1 ∧ 1 - d * 0 * x * 1 * y = 1 := by grind

theorem g_id (a b : α) : (0 * b + 1 * a) * 1 = a ∧ (1 * b + 0 * a) * 1 = b := by grind

theorem g_scale1 : (0 : α) = 1 * 0 ∧ (1 : α) = 1 * 1 ∧ (0 : α) = 1 * (0 * 1) := by grind

end Generic

/-! ### Field facts -/

theorem ne_of_val {a b : SF} (h : a.val ≠ b.val) : a ≠ b := fun e => h (congrArg Fin.val e)

theorem one_ne : (1 : SF) ≠ 0 := ne_of_val (by decide)

theorem two_ne : (2 : SF) ≠ 0 := ne_of_val (by decide)

theorem mul_ne {a b : SF} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := fun e => (mul_eq_zero a b e).elim ha hb

theorem pow_ne {a : SF} (ha : a ≠ 0) : ∀ n : Nat, a ^ n ≠ 0
  | 0 => by rw [Lean.Grind.Semiring.pow_zero]; exact one_ne
  | n + 1 => by rw [Lean.Grind.Semiring.pow_succ]; exact mul_ne (pow_ne ha n) ha

theorem cancel {a b c : SF} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  have e : (a - b) * c = 0 := by grind
  rcases mul_eq_zero _ _ e with e | e
  · grind
  · exact absurd e hc

theorem inv_one : Ed25519Spec.inv 1 = 1 := by
  have h := mul_inv 1 one_ne
  rw [Lean.Grind.Semiring.one_mul] at h
  exact h

theorem d_ne : dd ≠ 0 := by
  intro h
  have v := Ed25519Spec.d_val
  rw [h] at v
  exact absurd v (by decide)

/-- `d` is not a square in `GF(p)` (Euler's criterion, `d_euler`). -/
theorem nonsquare (r : SF) : r * r ≠ dd := by
  intro h
  have r0 : r ≠ 0 := by
    intro z
    apply d_ne
    rw [← h, z, Lean.Grind.Semiring.mul_zero]
  have e := d_euler
  rw [← h, Ed25519Spec.fpow_eq, Ed25519Spec.pow_two_mul,
    show 2 * ((Ed25519Spec.p - 1) / 2) = Ed25519Spec.p - 1 by decide, fermatF r r0] at e
  exact absurd (congrArg Fin.val e) (by decide)

/-! ### Affine points -/

/-- An affine point lies on the curve. -/
def OnC (P : SF × SF) : Prop := curveE dd P.1 P.2 = 0

/-- On the curve, `1 - d x^2 ≠ 0` (else `x^2 = -1` and `d = -1` is a square). -/
theorem m_ne {x y : SF} (h : curveE dd x y = 0) : 1 - dd * x ^ 2 ≠ 0 := by
  intro m
  exact nonsquare Ed25519Spec.sqrtM1 (by rw [Ed25519Spec.sqrtM1_sq, g_m _ _ _ h m])

/-- The identity behind completeness, for a square root `σ` of `-1`. -/
theorem key_identity (σ e x1 y1 x2 y2 : SF) (hσ : σ * σ = -1) (he : e = dd * x1 * x2 * y1 * y2)
    (he2 : e * e = 1) (h1 : curveE dd x1 y1 = 0) (h2 : curveE dd x2 y2 = 0) :
    (σ * x1 + e * y1) * (σ * x1 + e * y1) = dd * ((x1 * y1 * (σ * x2 + y2)) * (x1 * y1 * (σ * x2 + y2))) :=
  g_key σ e x1 y1 x2 y2 dd hσ he he2 h1 h2

/-- Completeness (Bernstein-Lange): `d x1 x2 y1 y2 ≠ ±1` for curve points. -/
theorem complete (x1 y1 x2 y2 : SF) (h1 : curveE dd x1 y1 = 0) (h2 : curveE dd x2 y2 = 0) (e : SF)
    (he : e = dd * x1 * x2 * y1 * y2) (he2 : e * e = 1) : False := by
  have e0 : e ≠ 0 := by intro z; rw [z] at he2; exact one_ne (by rw [← he2]; grind)
  have x1n : x1 ≠ 0 := by intro z; apply e0; rw [he, z]; grind
  have y1n : y1 ≠ 0 := by intro z; apply e0; rw [he, z]; grind
  have y2n : y2 ≠ 0 := by intro z; apply e0; rw [he, z]; grind
  have hs := Ed25519Spec.sqrtM1_sq
  have finish : ∀ σ : SF, σ * σ = -1 → σ * x2 + y2 ≠ 0 → False := by
    intro σ hσ w
    have k := key_identity σ e x1 y1 x2 y2 hσ he he2 h1 h2
    have u0 : x1 * y1 * (σ * x2 + y2) ≠ 0 := mul_ne (mul_ne x1n y1n) w
    have iu := mul_inv _ u0
    apply nonsquare ((σ * x1 + e * y1) * Ed25519Spec.inv (x1 * y1 * (σ * x2 + y2)))
    generalize Ed25519Spec.inv (x1 * y1 * (σ * x2 + y2)) = i at iu ⊢
    generalize x1 * y1 * (σ * x2 + y2) = u at k iu
    generalize σ * x1 + e * y1 = v at k
    grind
  by_cases w : Ed25519Spec.sqrtM1 * x2 + y2 = 0
  · apply finish (-Ed25519Spec.sqrtM1) (by grind)
    intro w'
    have : (2 : SF) * y2 = 0 := by grind
    rcases mul_eq_zero _ _ this with z | z
    · exact two_ne z
    · exact y2n z
  · exact finish _ hs w

/-- The two denominators of the addition law do not vanish on curve points. -/
theorem den_ne {x1 y1 x2 y2 : SF} (h1 : curveE dd x1 y1 = 0) (h2 : curveE dd x2 y2 = 0) :
    1 + dd * x1 * x2 * y1 * y2 ≠ 0 ∧ 1 - dd * x1 * x2 * y1 * y2 ≠ 0 :=
  ⟨fun z => complete x1 y1 x2 y2 h1 h2 _ rfl (by grind),
   fun z => complete x1 y1 x2 y2 h1 h2 _ rfl (by grind)⟩

/-- The affine addition law (§5.1.4, `a = -1`). -/
def aadd (P Q : SF × SF) : SF × SF :=
  ((P.1 * Q.2 + P.2 * Q.1) * Ed25519Spec.inv (1 + dd * P.1 * Q.1 * P.2 * Q.2),
   (P.2 * Q.2 + P.1 * Q.1) * Ed25519Spec.inv (1 - dd * P.1 * Q.1 * P.2 * Q.2))

/-- `P` is the fraction point `f`. -/
def Frac (P : SF × SF) (f : FP SF) : Prop :=
  f.xd ≠ 0 ∧ f.yd ≠ 0 ∧ P.1 * f.xd = f.xn ∧ P.2 * f.yd = f.yn

theorem frac_of (P : SF × SF) : Frac P (FP.of P.1 P.2) :=
  ⟨one_ne, one_ne, Lean.Grind.Semiring.mul_one _, Lean.Grind.Semiring.mul_one _⟩

theorem frac_add {P Q : SF × SF} {f g : FP SF} (hP : OnC P) (hQ : OnC Q) (hf : Frac P f) (hg : Frac Q g) :
    Frac (aadd P Q) (FP.add dd f g) := by
  obtain ⟨xn, xd, yn, yd⟩ := f
  obtain ⟨xc, xe, yc, ye⟩ := g
  obtain ⟨x1, y1⟩ := P
  obtain ⟨x2, y2⟩ := Q
  obtain ⟨hxd, hyd, hx, hy⟩ := hf
  obtain ⟨hxe, hye, hx2, hy2⟩ := hg
  simp only at hxd hyd hx hy hxe hye hx2 hy2
  subst hx hy hx2 hy2
  obtain ⟨dp, dm⟩ := den_ne hP hQ
  have ip := mul_inv _ dp
  have im := mul_inv _ dm
  have B0 : xd * yd * xe * ye ≠ 0 := mul_ne (mul_ne (mul_ne hxd hyd) hxe) hye
  unfold aadd FP.add
  simp only
  generalize Ed25519Spec.inv (1 + dd * x1 * x2 * y1 * y2) = i at ip
  generalize Ed25519Spec.inv (1 - dd * x1 * x2 * y1 * y2) = j at im
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : xd * yd * xe * ye + dd * (x1 * xd * (y1 * yd) * (x2 * xe) * (y2 * ye)) =
        (xd * yd * xe * ye) * (1 + dd * x1 * x2 * y1 * y2) := by grind
    rw [this]; exact mul_ne B0 dp
  · have : xd * yd * xe * ye - dd * (x1 * xd * (y1 * yd) * (x2 * xe) * (y2 * ye)) =
        (xd * yd * xe * ye) * (1 - dd * x1 * x2 * y1 * y2) := by grind
    rw [this]; exact mul_ne B0 dm
  · grind
  · grind

/-- A fraction point whose `curveF` vanishes is on the curve. -/
theorem onC_of_frac {P : SF × SF} {f : FP SF} (hf : Frac P f) (h : curveF dd f = 0) : OnC P := by
  obtain ⟨xn, xd, yn, yd⟩ := f
  obtain ⟨x, y⟩ := P
  obtain ⟨hxd, hyd, hx, hy⟩ := hf
  simp only at hxd hyd hx hy
  subst hx hy
  have e : curveE dd x y * (xd ^ 2 * yd ^ 2) = 0 := by
    unfold curveF at h; unfold curveE; grind
  rcases mul_eq_zero _ _ e with e | e
  · exact e
  · exact absurd e (mul_ne (pow_ne hxd 2) (pow_ne hyd 2))

/-- A vanishing certificate left side, on curve points. -/
theorem cert_zero {x1 y1 x2 y2 : SF} (h1 : curveE dd x1 y1 = 0) (h2 : curveE dd x2 y2 = 0) (k1 k2 : Nat) (t : SF)
    (h : ∃ A B : SF, (1 - dd * x1 ^ 2) ^ k1 * (1 - dd * x2 ^ 2) ^ k2 * t = curveE dd x1 y1 * A + curveE dd x2 y2 * B) :
    t = 0 := by
  obtain ⟨A, B, h⟩ := h
  rw [h1, h2] at h
  have z : (1 - dd * x1 ^ 2) ^ k1 * (1 - dd * x2 ^ 2) ^ k2 * t = 0 := by rw [h]; exact g_zero A B
  rcases mul_eq_zero _ _ z with z | z
  · exact absurd z (mul_ne (pow_ne (m_ne h1) k1) (pow_ne (m_ne h2) k2))
  · exact z

/-- Closure: the sum of curve points is on the curve. -/
theorem onC_aadd {P Q : SF × SF} (hP : OnC P) (hQ : OnC Q) : OnC (aadd P Q) :=
  onC_of_frac (frac_add hP hQ (frac_of P) (frac_of Q))
    (cert_zero hP hQ 2 2 _ (closure_cert dd P.1 P.2 Q.1 Q.2))

/-- The medial law `(P + Q) + (P + Q) = (P + P) + (Q + Q)`. -/
theorem medial {P Q : SF × SF} (hP : OnC P) (hQ : OnC Q) :
    aadd (aadd P Q) (aadd P Q) = aadd (aadd P P) (aadd Q Q) := by
  have hS := onC_aadd hP hQ
  have fS := frac_add hP hQ (frac_of P) (frac_of Q)
  have fL := frac_add hS hS fS fS
  have fR := frac_add (onC_aadd hP hP) (onC_aadd hQ hQ)
    (frac_add hP hP (frac_of P) (frac_of P)) (frac_add hQ hQ (frac_of Q) (frac_of Q))
  have cx := cert_zero hP hQ 4 4 _ (medial_x_cert dd P.1 P.2 Q.1 Q.2)
  have cy := cert_zero hP hQ 4 4 _ (medial_y_cert dd P.1 P.2 Q.1 Q.2)
  obtain ⟨lx, ly, lxe, lye⟩ := fL
  obtain ⟨rx, ry, rxe, rye⟩ := fR
  generalize aadd (aadd P Q) (aadd P Q) = L at lxe lye
  generalize aadd (aadd P P) (aadd Q Q) = R at rxe rye
  generalize FP.add dd (FP.add dd (FP.of P.1 P.2) (FP.of Q.1 Q.2)) (FP.add dd (FP.of P.1 P.2) (FP.of Q.1 Q.2)) = l
    at lx ly lxe lye cx cy
  generalize FP.add dd (FP.add dd (FP.of P.1 P.2) (FP.of P.1 P.2)) (FP.add dd (FP.of Q.1 Q.2) (FP.of Q.1 Q.2)) = r
    at rx ry rxe rye cx cy
  apply Prod.ext
  · apply cancel (mul_ne lx rx)
    rw [← lxe, ← rxe] at cx
    grind
  · apply cancel (mul_ne ly ry)
    rw [← lye, ← rye] at cy
    grind

/-- The neutral element `(0, 1)`. -/
def id0 : SF × SF := (0, 1)

theorem onC_id0 : OnC id0 := by unfold OnC id0 curveE; grind

theorem aadd_id0 (P : SF × SF) : aadd id0 P = P := by
  unfold aadd id0
  simp only
  rw [(g_den dd P.1 P.2).1, (g_den dd P.1 P.2).2, inv_one]
  exact Prod.ext (g_id P.1 P.2).1 (g_id P.1 P.2).2

/-- Doubling. -/
def adbl (P : SF × SF) : SF × SF := aadd P P

theorem adbl_id0 : adbl id0 = id0 := aadd_id0 id0

/-! ### Extended coordinates -/

/-- The extended coordinates `(l x, l y, l, l x y)` of `(x, y)`. -/
def scale (l : SF) (P : SF × SF) : Point := ⟨l * P.1, l * P.2, l, l * (P.1 * P.2)⟩

/-- `X` represents the curve point `P`. -/
def Rep (X : Point) (P : SF × SF) : Prop := OnC P ∧ ∃ l : SF, l ≠ 0 ∧ X = scale l P

/-- `point_add` of representatives represents the affine sum. -/
theorem add_scale (l m : SF) {P Q : SF × SF} (hP : OnC P) (hQ : OnC Q) :
    pointAdd (scale l P) (scale m Q) =
      scale (4 * (l * m) * (l * m) * (1 + dd * P.1 * Q.1 * P.2 * Q.2) * (1 - dd * P.1 * Q.1 * P.2 * Q.2))
        (aadd P Q) := by
  obtain ⟨dp, dm⟩ := den_ne hP hQ
  have ip := mul_inv _ dp
  have im := mul_inv _ dm
  obtain ⟨x1, y1⟩ := P
  obtain ⟨x2, y2⟩ := Q
  unfold pointAdd scale aadd
  simp only
  generalize Ed25519Spec.inv (1 + dd * x1 * x2 * y1 * y2) = i at ip
  generalize Ed25519Spec.inv (1 - dd * x1 * x2 * y1 * y2) = j at im
  rw [Point.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem rep_add {X Y : Point} {P Q : SF × SF} (hX : Rep X P) (hY : Rep Y Q) : Rep (pointAdd X Y) (aadd P Q) := by
  obtain ⟨hP, l, hl, rfl⟩ := hX
  obtain ⟨hQ, m, hm, rfl⟩ := hY
  refine ⟨onC_aadd hP hQ, _, ?_, add_scale l m hP hQ⟩
  obtain ⟨dp, dm⟩ := den_ne hP hQ
  have four : (4 : SF) ≠ 0 := ne_of_val (by decide)
  exact mul_ne (mul_ne (mul_ne (mul_ne four (mul_ne hl hm)) (mul_ne hl hm)) dp) dm

theorem rep_identity : Rep Ed25519Spec.identity id0 :=
  ⟨onC_id0, 1, one_ne, by
    unfold Ed25519Spec.identity scale id0; rw [Point.mk.injEq]
    exact ⟨g_scale1.1, g_scale1.2.1, rfl, g_scale1.2.2⟩⟩

theorem rep_onC {X : Point} {P : SF × SF} (h : Rep X P) : OnC P := h.1

/-- A curve point as `point_decompress` returns it. -/
theorem rep_onCurve {X : Point} (h : OnCurve X) : Rep X (X.x, X.y) := by
  obtain ⟨hz, ht, hc⟩ := h
  refine ⟨?_, 1, one_ne, ?_⟩
  · unfold OnC curveE; simp only; grind
  · obtain ⟨x, y, z, t⟩ := X
    simp only at hz ht
    subst hz ht
    unfold scale; rw [Point.mk.injEq]; grind

/-- Two representatives of one point differ by a non-zero factor. -/
theorem rep_unique {X Y : Point} {P : SF × SF} (hX : Rep X P) (hY : Rep Y P) :
    ∃ μ : SF, μ ≠ 0 ∧ Y = ⟨μ * X.x, μ * X.y, μ * X.z, μ * X.t⟩ := by
  obtain ⟨_, l, hl, rfl⟩ := hX
  obtain ⟨_, m, hm, rfl⟩ := hY
  have il := mul_inv _ hl
  refine ⟨m * Ed25519Spec.inv l, ?_, ?_⟩
  · intro z
    rcases mul_eq_zero _ _ z with z | z
    · exact hm z
    · rw [z, Lean.Grind.Semiring.mul_zero] at il; exact one_ne il.symm
  · unfold scale
    simp only
    generalize Ed25519Spec.inv l = i at il
    rw [Point.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- `point_equal` of representatives compares the affine points. -/
theorem pointEqual_rep {X Y : Point} {P Q : SF × SF} (hX : Rep X P) (hY : Rep Y Q) :
    pointEqual X Y = decide (P = Q) := by
  obtain ⟨_, l, hl, rfl⟩ := hX
  obtain ⟨_, m, hm, rfl⟩ := hY
  have key : ∀ a b : SF, (l * a * m - m * b * l = 0) ↔ a = b := by
    intro a b
    constructor
    · intro h
      have e : (l * m) * (a - b) = 0 := by grind
      rcases mul_eq_zero _ _ e with e | e
      · exact absurd e (mul_ne hl hm)
      · grind
    · intro h; subst h; grind
  unfold pointEqual scale
  simp only
  by_cases h : P = Q
  · subst h
    simp [(key P.1 P.1).mpr rfl, (key P.2 P.2).mpr rfl]
  · rw [show decide (P = Q) = false from decide_eq_false h]
    have h' : ¬ (P.1 = Q.1 ∧ P.2 = Q.2) := fun ⟨a, b⟩ => h (Prod.ext a b)
    rw [← key P.1 Q.1, ← key P.2 Q.2] at h'
    by_cases a : l * P.1 * m - m * Q.1 * l = 0
    · rw [decide_eq_true a, Bool.true_and]
      exact decide_eq_false (fun b => h' ⟨a, b⟩)
    · rw [decide_eq_false a, Bool.false_and]

/-! ### Scalar multiplication -/

/-- The §6 double-and-add loop on affine points. -/
def aMulAux : Nat → Nat → SF × SF → SF × SF → SF × SF
  | 0, _, _, Q => Q
  | fuel + 1, s, P, Q => if s = 0 then Q else aMulAux fuel (s / 2) (aadd P P) (if s % 2 = 1 then aadd Q P else Q)

/-- `[k]P`. -/
def aMul (k : Nat) (P : SF × SF) : SF × SF := aMulAux k k P id0

/-- `[8]P`, three doublings. -/
def a8 (P : SF × SF) : SF × SF := adbl (adbl (adbl P))

theorem rep_aux : ∀ (fuel s : Nat) (X Y : Point) (P Q : SF × SF), Rep X P → Rep Y Q →
    Rep (pointMulAux fuel s X Y) (aMulAux fuel s P Q) := by
  intro fuel
  induction fuel with
  | zero => intro s X Y P Q _ hY; exact hY
  | succ fuel ih =>
    intro s X Y P Q hX hY
    unfold pointMulAux aMulAux
    by_cases s0 : s = 0
    · rw [if_pos s0, if_pos s0]; exact hY
    · rw [if_neg s0, if_neg s0]
      apply ih _ _ _ _ _ (rep_add hX hX)
      by_cases o : s % 2 = 1
      · rw [if_pos o, if_pos o]; exact rep_add hY hX
      · rw [if_neg o, if_neg o]; exact hY

theorem rep_pointMul (k : Nat) {X : Point} {P : SF × SF} (h : Rep X P) : Rep (pointMul k X) (aMul k P) :=
  rep_aux k k X Ed25519Spec.identity P id0 h rep_identity

theorem rep_mul8 {X : Point} {P : SF × SF} (h : Rep X P) : Rep (mul8 X) (a8 P) :=
  rep_add (rep_add (rep_add h h) (rep_add h h)) (rep_add (rep_add h h) (rep_add h h))

theorem onC_aux : ∀ (fuel s : Nat) (P Q : SF × SF), OnC P → OnC Q → OnC (aMulAux fuel s P Q) := by
  intro fuel
  induction fuel with
  | zero => intro s P Q _ hQ; exact hQ
  | succ fuel ih =>
    intro s P Q hP hQ
    unfold aMulAux
    by_cases s0 : s = 0
    · rw [if_pos s0]; exact hQ
    · rw [if_neg s0]
      apply ih _ _ _ (onC_aadd hP hP)
      by_cases o : s % 2 = 1
      · rw [if_pos o]; exact onC_aadd hQ hP
      · rw [if_neg o]; exact hQ

/-- Doubling commutes with the loop (the medial law). -/
theorem aux_dbl : ∀ (fuel s : Nat) (P Q : SF × SF), OnC P → OnC Q →
    aMulAux fuel s (adbl P) (adbl Q) = adbl (aMulAux fuel s P Q) := by
  intro fuel
  induction fuel with
  | zero => intro s P Q _ _; rfl
  | succ fuel ih =>
    intro s P Q hP hQ
    unfold aMulAux
    by_cases s0 : s = 0
    · rw [if_pos s0, if_pos s0]
    · rw [if_neg s0, if_neg s0]
      have hP2 := onC_aadd hP hP
      by_cases o : s % 2 = 1
      · rw [if_pos o, if_pos o]
        rw [show aadd (adbl Q) (adbl P) = adbl (aadd Q P) from (medial hQ hP).symm]
        exact ih _ _ _ hP2 (onC_aadd hQ hP)
      · rw [if_neg o, if_neg o]
        exact ih _ _ _ hP2 hQ

theorem aMul_adbl (k : Nat) {P : SF × SF} (hP : OnC P) : aMul k (adbl P) = adbl (aMul k P) := by
  unfold aMul
  conv => lhs; rw [← adbl_id0]
  exact aux_dbl k k P id0 hP onC_id0

/-- `[k]([8]P) = [8]([k]P)`. -/
theorem aMul_a8 (k : Nat) {P : SF × SF} (hP : OnC P) : aMul k (a8 P) = a8 (aMul k P) := by
  have h1 : OnC (adbl P) := onC_aadd hP hP
  have h2 : OnC (adbl (adbl P)) := onC_aadd h1 h1
  unfold a8
  rw [aMul_adbl k h2, aMul_adbl k h1, aMul_adbl k hP]

/-- `[8]P` by the §6 loop is three doublings. -/
theorem aMul_eight (P : SF × SF) : aMul 8 P = a8 P := by
  show aadd id0 (adbl (adbl (adbl P))) = a8 P
  rw [aadd_id0]; rfl

/-- **§6 `point_mul(8, X)` and three doublings are the same projective
point.** -/
theorem pointMul_eight {X : Point} {P : SF × SF} (h : Rep X P) :
    ∃ μ : SF, μ ≠ 0 ∧ pointMul 8 X = ⟨μ * (mul8 X).x, μ * (mul8 X).y, μ * (mul8 X).z, μ * (mul8 X).t⟩ := by
  have r := rep_pointMul 8 h
  rw [aMul_eight] at r
  exact rep_unique (rep_mul8 h) r

/-! ### Against RFC 8032 §5.1.7 -/

theorem onCurve_B : OnCurve Ed25519Spec.B := by
  unfold OnCurve
  decide +kernel

/-- The Brava-only rejection: `[8]A` or `[8]R` is the neutral element
(`A` or `R` of small order). -/
def smallOrder (pk sig : List Nat) : Bool :=
  match Ed25519Spec.decompress (sig.take 32), Ed25519Spec.decompress pk with
  | some R, some A => pointEqual (pointMul 8 A) Ed25519Spec.identity || pointEqual (pointMul 8 R) Ed25519Spec.identity
  | _, _ => false

/-- **`verify_ed25519` accepts exactly when RFC 8032 §5.1.7 (cofactored)
accepts, the message has at most `MAX_LENGTH - 64` octets, and neither
`A` nor `R` has small order.** -/
theorem verifyEd25519_rfc (pk M sig : List Nat) (hpk : ∀ b ∈ pk, b < 256)
    (hM : ∀ b ∈ M, b < 256) (hsig : ∀ b ∈ sig, b < 256) :
    verifyEd25519 pk M sig =
      (Ed25519Spec.verify pk M sig && decide (M.length ≤ maxLength - 64) && !smallOrder pk sig) := by
  rw [verifyEd25519_eq pk M sig hpk hM hsig]
  unfold verifyStrict Ed25519Spec.verify smallOrder
  by_cases hl : pk.length ≠ 32 ∨ sig.length ≠ 64
  · rw [if_pos (Or.inl hl), if_pos hl]; rfl
  rw [if_neg hl]
  by_cases hm : M.length > maxLength - 64
  · rw [if_pos (Or.inr hm)]
    simp only [show decide (M.length ≤ maxLength - 64) = false by simp; omega, Bool.and_false, Bool.false_and]
  rw [if_neg (fun h => h.elim hl hm), show decide (M.length ≤ maxLength - 64) = true by simp; omega,
    Bool.and_true]
  dsimp only
  cases hR : Ed25519Spec.decompress (sig.take 32) with
  | none => simp
  | some R =>
    cases hA : Ed25519Spec.decompress pk with
    | none => simp
    | some A =>
      simp only
      have rR := rep_onCurve (decompress_onCurve _ _ hR)
      have rA := rep_onCurve (decompress_onCurve _ _ hA)
      have rB := rep_onCurve onCurve_B
      have oA := rep_onC rA
      have small : (pointEqual (mul8 A) Ed25519Spec.identity = true ∨ pointEqual (mul8 R) Ed25519Spec.identity = true) ↔
          (pointEqual (pointMul 8 A) Ed25519Spec.identity || pointEqual (pointMul 8 R) Ed25519Spec.identity) = true := by
        rw [pointEqual_rep (rep_mul8 rA) rep_identity, pointEqual_rep (rep_mul8 rR) rep_identity,
          pointEqual_rep (rep_pointMul 8 rA) rep_identity, pointEqual_rep (rep_pointMul 8 rR) rep_identity,
          aMul_eight, aMul_eight, Bool.or_eq_true]
      have main : ∀ k S : Nat,
          pointEqual (mul8 (pointMul S Ed25519Spec.B)) (pointAdd (mul8 R) (pointMul k (mul8 A))) =
            pointEqual (pointMul 8 (pointMul S Ed25519Spec.B)) (pointAdd (pointMul 8 R) (pointMul 8 (pointMul k A))) := by
        intro k S
        rw [pointEqual_rep (rep_mul8 (rep_pointMul S rB)) (rep_add (rep_mul8 rR) (rep_pointMul k (rep_mul8 rA))),
          pointEqual_rep (rep_pointMul 8 (rep_pointMul S rB))
            (rep_add (rep_pointMul 8 rR) (rep_pointMul 8 (rep_pointMul k rA))),
          aMul_eight, aMul_eight, aMul_eight, aMul_a8 k oA]
      by_cases hs : Ed25519Spec.fromLE (sig.drop 32) < Ed25519Spec.L
      · rw [if_neg (fun n => n hs), if_neg (show ¬ (Ed25519Spec.fromLE (sig.drop 32) ≥ Ed25519Spec.L) by omega), main]
        by_cases h3 : pointEqual (mul8 A) Ed25519Spec.identity = true ∨ pointEqual (mul8 R) Ed25519Spec.identity = true
        · rw [if_pos h3, small.mp h3]
          simp
        · rw [if_neg h3]
          have h3' : (pointEqual (pointMul 8 A) Ed25519Spec.identity || pointEqual (pointMul 8 R) Ed25519Spec.identity) = false := by
            cases e : (pointEqual (pointMul 8 A) Ed25519Spec.identity || pointEqual (pointMul 8 R) Ed25519Spec.identity)
            · rfl
            · exact absurd (small.mpr e) h3
          rw [h3']
          simp
      · rw [if_pos hs, if_pos (show Ed25519Spec.fromLE (sig.drop 32) ≥ Ed25519Spec.L by omega)]; simp

/-- **`ed25519_public_key_valid` accepts exactly the keys that decode
(RFC 8032 §5.1.3) to a point `A` with `[8]A` not the neutral element.** -/
theorem publicKeyValid_eq (pk : List Nat) (hpk : ∀ b ∈ pk, b < 256) :
    publicKeyValid pk = match Ed25519Spec.decompress pk with
      | some A => !pointEqual (pointMul 8 A) Ed25519Spec.identity
      | none => false := by
  unfold publicKeyValid
  rw [decodeField_32 curveD rfl, decodeField_32 sqrtMinusOne rfl]
  simp only [Option.isSome_some, Bool.not_true, Bool.false_eq_true, or_self, if_false, Option.getD_some]
  have td : toS (fieldAdd (decodeFixed curveD) (decodeFixed curveD)) = Ed25519Spec.d + Ed25519Spec.d := by
    rw [toS_add, curveD_eq]
  cases hA : Ed25519Spec.decompress pk with
  | none =>
    rw [decode_none _ _ _ hpk curveD_eq sqrtMinusOne_eq hA]
    simp
  | some A =>
    obtain ⟨a, ha, haA⟩ := decode_some _ _ _ hpk curveD_eq sqrtMinusOne_eq _ hA
    rw [ha]
    simp only [Option.isSome_some, Bool.not_true, Bool.false_eq_true, if_false, Option.getD_some]
    have rA := rep_onCurve (decompress_onCurve _ _ hA)
    rw [pointMatches_eq, cofactor_eq _ _ td, identity_eq, haA, pointEqual_rep (rep_mul8 rA) rep_identity,
      pointEqual_rep (rep_pointMul 8 rA) rep_identity, aMul_eight]

end NetCrypto.Ed25519Group
