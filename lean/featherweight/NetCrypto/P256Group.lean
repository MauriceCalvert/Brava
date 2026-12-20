import NetCrypto.CurveComponents
import NetCrypto.P256Field
import NetCrypto.P256Protocol
/-!
# Associativity of the P-256 point sum

`curveAssoc`: `addSpec` is associative on the points of
`y^2 = x^3 - 3x + b` over `Fin p`, for the P-256 coefficient `b`, with no
hypothesis left. `scalar_multiply_correct_curve` is
`P256Field.scalar_multiply_correct_p` with the hypothesis discharged.

The proof uses the complete projective addition `addC` of Renes, Costello
and Batina (a = -3):

* every curve point `P` has a projective form `rep P`, and for curve points
  `addC (rep P) (rep Q) = s * rep (addSpec P Q)` with `s ≠ 0` (`addC_rep`);
  the cases are the chord, the tangent, the sum of a point and its negative,
  and the identity. The scale is nonzero because the curve has no point of
  order two (`noRoot_p`: `x^3 - 3x + b` has no root modulo `p`, decided from
  `x^p mod f` and a Bezout relation);
* `addC (s * A) B = s^2 * addC A B`, so both bracketings of a triple sum are
  nonzero multiples of `rep` of the two `addSpec` bracketings;
* the two bracketings of `addC` on affine inputs have proportional
  coordinates modulo the curve equations (`crossXZ`, `crossYZ`), which forces
  the two points to be equal.

Every polynomial identity is a `CurveComponents.ycheck` run by the kernel.
-/
namespace NetCrypto.P256Group
open Lean.Grind NetCrypto.Kronecker NetCrypto.CurveComponents
open NetCrypto.P256Domain NetCrypto.P256Points NetCrypto.P256Scalar NetCrypto.P256Field

/-! ### Projective addition -/

section proj
variable {F : Type} [CommRing F]

/-- Complete addition on `Y^2 Z = X^3 - 3 X Z^2 + b Z^3` (Renes, Costello,
Batina 2016, algorithm 4 written out). -/
def addC (b : F) : F × F × F → F × F × F → F × F × F
  | (a1, b1, c1), (a2, b2, c2) =>
    let xy := a1 * b2 + a2 * b1
    let yz := b1 * c2 + b2 * c1
    let xz := a1 * c2 + a2 * c1
    let zz := c1 * c2
    let xx := a1 * a2
    let yy := b1 * b2
    let u := yy + 3 * xz - 3 * b * zz
    let v := yy - 3 * xz + 3 * b * zz
    let w := 3 * b * xz - 3 * xx - 9 * zz
    let t := 3 * xx - 3 * zz
    (xy * u - yz * w, v * u + t * w, yz * v + xy * t)

def smul (s : F) : F × F × F → F × F × F
  | (a, c, d) => (s * a, s * c, s * d)

theorem addC_smul_left (b s : F) (A B : F × F × F) :
    addC b (smul s A) B = smul (s * s) (addC b A B) := by
  obtain ⟨a1, b1, c1⟩ := A; obtain ⟨a2, b2, c2⟩ := B
  simp only [addC, smul, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> grind

theorem addC_smul_right (b s : F) (A B : F × F × F) :
    addC b A (smul s B) = smul (s * s) (addC b A B) := by
  obtain ⟨a1, b1, c1⟩ := A; obtain ⟨a2, b2, c2⟩ := B
  simp only [addC, smul, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> grind

theorem smul_smul (s t : F) (A : F × F × F) : smul s (smul t A) = smul (s * t) A := by
  obtain ⟨a, c, d⟩ := A
  simp only [smul, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> grind

end proj

/-! ### The same addition on expressions -/

def addCP (P Q : PE × PE × PE) : PE × PE × PE :=
  let a1 := P.1; let b1 := P.2.1; let c1 := P.2.2
  let a2 := Q.1; let b2 := Q.2.1; let c2 := Q.2.2
  let bb := PE.var 6
  let xy := PE.add (.mul a1 b2) (.mul a2 b1)
  let yz := PE.add (.mul b1 c2) (.mul b2 c1)
  let xz := PE.add (.mul a1 c2) (.mul a2 c1)
  let zz := PE.mul c1 c2
  let xx := PE.mul a1 a2
  let yy := PE.mul b1 b2
  let u := PE.sub (.add yy (.mul (.num 3) xz)) (.mul (.mul (.num 3) bb) zz)
  let v := PE.add (.sub yy (.mul (.num 3) xz)) (.mul (.mul (.num 3) bb) zz)
  let w := PE.sub (.sub (.mul (.mul (.num 3) bb) xz) (.mul (.num 3) xx)) (.mul (.num 9) zz)
  let t := PE.sub (.mul (.num 3) xx) (.mul (.num 3) zz)
  (.sub (.mul xy u) (.mul yz w), .add (.mul v u) (.mul t w), .add (.mul yz v) (.mul xy t))

section link
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type} [CommRing α]

def dn (xs : List α) (P : PE × PE × PE) : α × α × α := (P.1.denote xs, P.2.1.denote xs, P.2.2.denote xs)

theorem addCP_denote (xs : List α) (P Q : PE × PE × PE) :
    dn xs (addCP P Q) = addC (xs.getD 6 0) (dn xs P) (dn xs Q) := by
  obtain ⟨a1, b1, c1⟩ := P; obtain ⟨a2, b2, c2⟩ := Q
  have h3 : Int.cast (R := α) 3 = 3 := Ring.intCast_ofNat 3
  have h9 : Int.cast (R := α) 9 = 9 := Ring.intCast_ofNat 9
  simp only [addCP, addC, dn, PE.denote, h3, h9]

theorem addCP_1 (xs : List α) (P Q : PE × PE × PE) :
    (addCP P Q).1.denote xs = (addC (xs.getD 6 0) (dn xs P) (dn xs Q)).1 :=
  congrArg Prod.fst (addCP_denote xs P Q)
theorem addCP_2 (xs : List α) (P Q : PE × PE × PE) :
    (addCP P Q).2.1.denote xs = (addC (xs.getD 6 0) (dn xs P) (dn xs Q)).2.1 :=
  congrArg (fun T => T.2.1) (addCP_denote xs P Q)
theorem addCP_3 (xs : List α) (P Q : PE × PE × PE) :
    (addCP P Q).2.2.denote xs = (addC (xs.getD 6 0) (dn xs P) (dn xs Q)).2.2 :=
  congrArg (fun T => T.2.2) (addCP_denote xs P Q)

end link

/-! ### The identities, checked by the kernel

Variables: `x1 y1 x2 y2 x3 y3 b` are 0 to 6. -/

section exprs
def vX1 : PE := .var 0
def vY1 : PE := .var 1
def vX2 : PE := .var 2
def vY2 : PE := .var 3
def pP : PE × PE × PE := (.var 0, .var 1, .num 1)
def pQ : PE × PE × PE := (.var 2, .var 3, .num 1)
def pR : PE × PE × PE := (.var 4, .var 5, .num 1)
/-- The negative of `pP`. -/
def pN : PE × PE × PE := (.var 0, .sub (.num 0) (.var 1), .num 1)

-- chord through `pP`, `pQ`
def dE : PE := .sub vX2 vX1
def chordN : PE := .sub (.pow (.sub vY2 vY1) 2) (.mul (.add vX1 vX2) (.pow dE 2))
def chordM : PE := .sub (.mul (.sub vY2 vY1) (.sub (.mul vX1 (.pow dE 2)) chordN)) (.mul vY1 (.pow dE 3))
def chordD : PE :=
  .sub (.mul (.sub (.num 0) (.add vY1 vY2))
      (.add (.sub (.mul (.pow dE 2) vX1) (.pow (.add vY1 vY2) 2)) (.mul (.add vX1 vX2) (.pow dE 2))))
    (.mul vY1 (.pow dE 3))
def chordX : PE := .sub (.mul (addCP pP pQ).1 (.pow dE 2)) (.mul chordN (addCP pP pQ).2.2)
def chordY : PE := .sub (.mul (addCP pP pQ).2.1 (.pow dE 3)) (.mul chordM (addCP pP pQ).2.2)
def chordZ : PE := .sub (addCP pP pQ).2.2 chordD

-- tangent at `pP`
def tanL : PE := .sub (.mul (.num 3) (.pow vX1 2)) (.num 3)
def tanN : PE := .sub (.pow tanL 2) (.mul (.mul (.num 8) vX1) (.pow vY1 2))
def tanM : PE := .sub (.mul tanL (.sub (.mul (.mul (.num 4) vX1) (.pow vY1 2)) tanN)) (.mul (.num 8) (.pow vY1 4))
def tanX : PE := .sub (.mul (addCP pP pP).1 (.mul (.num 4) (.pow vY1 2))) (.mul tanN (addCP pP pP).2.2)
def tanY : PE := .sub (.mul (addCP pP pP).2.1 (.mul (.num 8) (.pow vY1 3))) (.mul tanM (addCP pP pP).2.2)
def tanZ : PE := .sub (addCP pP pP).2.2 (.mul (.num 8) (.pow vY1 3))

-- `pP` plus its negative
def invX : PE := (addCP pP pN).1
def invY : PE := .sub (addCP pP pN).2.1 tanM
def invZ : PE := (addCP pP pN).2.2

-- the two bracketings
def bracketL : PE × PE × PE := addCP (addCP pP pQ) pR
def bracketM : PE × PE × PE := addCP pP (addCP pQ pR)
def crossXZ : PE := .sub (.mul bracketL.1 bracketM.2.2) (.mul bracketM.1 bracketL.2.2)
def crossYZ : PE := .sub (.mul bracketL.2.1 bracketM.2.2) (.mul bracketM.2.1 bracketL.2.2)
end exprs

theorem chordX_ok : ycheck chordX = true := by decide +kernel
theorem chordY_ok : ycheck chordY = true := by decide +kernel
theorem chordZ_ok : ycheck chordZ = true := by decide +kernel
theorem tanX_ok : ycheck tanX = true := by decide +kernel
theorem tanY_ok : ycheck tanY = true := by decide +kernel
theorem tanZ_ok : ycheck tanZ = true := by decide +kernel
theorem invX_ok : ycheck invX = true := by decide +kernel
theorem invY_ok : ycheck invY = true := by decide +kernel
theorem invZ_ok : ycheck invZ = true := by decide +kernel
theorem crossXZ_ok : ycheck crossXZ = true := by decide +kernel
theorem crossYZ_ok : ycheck crossYZ = true := by decide +kernel

/-! ### The identities in a commutative ring -/

section facts
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type} [CommRing α] (b x1 y1 x2 y2 x3 y3 : α)
  (h1 : y1 * y1 = x1 ^ 3 - 3 * x1 + b) (h2 : y2 * y2 = x2 ^ 3 - 3 * x2 + b)
  (h3 : y3 * y3 = x3 ^ 3 - 3 * x3 + b)

theorem dn_pP : dn [x1, y1, x2, y2, x3, y3, b] pP = (x1, y1, 1) := by
  simp only [dn, pP, PE.denote, List.getD_cons_zero, List.getD_cons_succ, Ring.intCast_one]
theorem dn_pQ : dn [x1, y1, x2, y2, x3, y3, b] pQ = (x2, y2, 1) := by
  simp only [dn, pQ, PE.denote, List.getD_cons_zero, List.getD_cons_succ, Ring.intCast_one]
theorem dn_pR : dn [x1, y1, x2, y2, x3, y3, b] pR = (x3, y3, 1) := by
  simp only [dn, pR, PE.denote, List.getD_cons_zero, List.getD_cons_succ, Ring.intCast_one]
theorem dn_pN : dn [x1, y1, x2, y2, x3, y3, b] pN = (x1, -y1, 1) := by
  simp only [dn, pN, PE.denote, List.getD_cons_zero, List.getD_cons_succ, Ring.intCast_one,
    Ring.intCast_zero, Prod.mk.injEq, true_and, and_true]
  grind
theorem getD_b : [x1, y1, x2, y2, x3, y3, b].getD 6 0 = b := rfl

theorem eq_of_sub {a c : α} (h : a - c = 0) : a = c := by grind

theorem int3 : Int.cast (R := α) 3 = 3 := Ring.intCast_ofNat 3
theorem int4 : Int.cast (R := α) 4 = 4 := Ring.intCast_ofNat 4
theorem int8 : Int.cast (R := α) 8 = 8 := Ring.intCast_ofNat 8

include h1 h2 in
theorem chord_facts :
    (addC b (x1, y1, 1) (x2, y2, 1)).1 * (x2 - x1) ^ 2 =
        ((y2 - y1) ^ 2 - (x1 + x2) * (x2 - x1) ^ 2) * (addC b (x1, y1, 1) (x2, y2, 1)).2.2 ∧
    (addC b (x1, y1, 1) (x2, y2, 1)).2.1 * (x2 - x1) ^ 3 =
        ((y2 - y1) * (x1 * (x2 - x1) ^ 2 - ((y2 - y1) ^ 2 - (x1 + x2) * (x2 - x1) ^ 2))
          - y1 * (x2 - x1) ^ 3) * (addC b (x1, y1, 1) (x2, y2, 1)).2.2 ∧
    (addC b (x1, y1, 1) (x2, y2, 1)).2.2 =
        (0 - (y1 + y2)) * ((x2 - x1) ^ 2 * x1 - (y1 + y2) ^ 2 + (x1 + x2) * (x2 - x1) ^ 2) - y1 * (x2 - x1) ^ 3 := by
  have eX := ycheck_sound x1 y1 x2 y2 x1 y1 b h1 h2 h1 chordX_ok
  have eY := ycheck_sound x1 y1 x2 y2 x1 y1 b h1 h2 h1 chordY_ok
  have eZ := ycheck_sound x1 y1 x2 y2 x1 y1 b h1 h2 h1 chordZ_ok
  simp only [chordX, chordY, chordZ, chordN, chordM, chordD, dE, vX1, vY1, vX2, vY2, PE.denote,
    addCP_1, addCP_2, addCP_3, dn_pP, dn_pQ, getD_b, List.getD_cons_zero, List.getD_cons_succ,
    Ring.intCast_zero] at eX eY eZ
  exact ⟨eq_of_sub eX, eq_of_sub eY, eq_of_sub eZ⟩

include h1 in
theorem tan_facts :
    (addC b (x1, y1, 1) (x1, y1, 1)).1 * (4 * y1 ^ 2) =
        ((3 * x1 ^ 2 - 3) ^ 2 - 8 * x1 * y1 ^ 2) * (addC b (x1, y1, 1) (x1, y1, 1)).2.2 ∧
    (addC b (x1, y1, 1) (x1, y1, 1)).2.1 * (8 * y1 ^ 3) =
        ((3 * x1 ^ 2 - 3) * (4 * x1 * y1 ^ 2 - ((3 * x1 ^ 2 - 3) ^ 2 - 8 * x1 * y1 ^ 2)) - 8 * y1 ^ 4)
          * (addC b (x1, y1, 1) (x1, y1, 1)).2.2 ∧
    (addC b (x1, y1, 1) (x1, y1, 1)).2.2 = 8 * y1 ^ 3 := by
  have eX := ycheck_sound x1 y1 x1 y1 x1 y1 b h1 h1 h1 tanX_ok
  have eY := ycheck_sound x1 y1 x1 y1 x1 y1 b h1 h1 h1 tanY_ok
  have eZ := ycheck_sound x1 y1 x1 y1 x1 y1 b h1 h1 h1 tanZ_ok
  simp only [tanX, tanY, tanZ, tanN, tanM, tanL, vX1, vY1, PE.denote, int3, int4, int8,
    addCP_1, addCP_2, addCP_3, dn_pP, getD_b, List.getD_cons_zero, List.getD_cons_succ] at eX eY eZ
  exact ⟨eq_of_sub eX, eq_of_sub eY, eq_of_sub eZ⟩

include h1 in
theorem inv_facts :
    (addC b (x1, y1, 1) (x1, -y1, 1)).1 = 0 ∧
    (addC b (x1, y1, 1) (x1, -y1, 1)).2.1 =
        (3 * x1 ^ 2 - 3) * (4 * x1 * y1 ^ 2 - ((3 * x1 ^ 2 - 3) ^ 2 - 8 * x1 * y1 ^ 2)) - 8 * y1 ^ 4 ∧
    (addC b (x1, y1, 1) (x1, -y1, 1)).2.2 = 0 := by
  have h1' : (-y1) * (-y1) = x1 ^ 3 - 3 * x1 + b := by grind
  have eX := ycheck_sound x1 y1 x1 (-y1) x1 y1 b h1 h1' h1 invX_ok
  have eY := ycheck_sound x1 y1 x1 (-y1) x1 y1 b h1 h1' h1 invY_ok
  have eZ := ycheck_sound x1 y1 x1 (-y1) x1 y1 b h1 h1' h1 invZ_ok
  simp only [invX, invY, invZ, tanM, tanN, tanL, vX1, vY1, PE.denote, int3, int4, int8,
    addCP_1, addCP_2, addCP_3, dn_pP, dn_pN, getD_b, List.getD_cons_zero, List.getD_cons_succ] at eX eY eZ
  exact ⟨eX, eq_of_sub eY, eZ⟩

include h1 h2 h3 in
theorem cross_facts :
    (addC b (addC b (x1, y1, 1) (x2, y2, 1)) (x3, y3, 1)).1 *
        (addC b (x1, y1, 1) (addC b (x2, y2, 1) (x3, y3, 1))).2.2 =
      (addC b (x1, y1, 1) (addC b (x2, y2, 1) (x3, y3, 1))).1 *
        (addC b (addC b (x1, y1, 1) (x2, y2, 1)) (x3, y3, 1)).2.2 ∧
    (addC b (addC b (x1, y1, 1) (x2, y2, 1)) (x3, y3, 1)).2.1 *
        (addC b (x1, y1, 1) (addC b (x2, y2, 1) (x3, y3, 1))).2.2 =
      (addC b (x1, y1, 1) (addC b (x2, y2, 1) (x3, y3, 1))).2.1 *
        (addC b (addC b (x1, y1, 1) (x2, y2, 1)) (x3, y3, 1)).2.2 := by
  have e1 := ycheck_sound x1 y1 x2 y2 x3 y3 b h1 h2 h3 crossXZ_ok
  have e2 := ycheck_sound x1 y1 x2 y2 x3 y3 b h1 h2 h3 crossYZ_ok
  have dL : dn [x1, y1, x2, y2, x3, y3, b] bracketL = addC b (addC b (x1, y1, 1) (x2, y2, 1)) (x3, y3, 1) := by
    rw [bracketL, addCP_denote, addCP_denote, dn_pP, dn_pQ, dn_pR, getD_b]
  have dM : dn [x1, y1, x2, y2, x3, y3, b] bracketM = addC b (x1, y1, 1) (addC b (x2, y2, 1) (x3, y3, 1)) := by
    rw [bracketM, addCP_denote, addCP_denote, dn_pP, dn_pQ, dn_pR, getD_b]
  simp only [crossXZ, crossYZ, PE.denote] at e1 e2
  have l1 : bracketL.1.denote [x1, y1, x2, y2, x3, y3, b] = _ := congrArg Prod.fst dL
  have l2 : bracketL.2.1.denote [x1, y1, x2, y2, x3, y3, b] = _ := congrArg (fun T => T.2.1) dL
  have l3 : bracketL.2.2.denote [x1, y1, x2, y2, x3, y3, b] = _ := congrArg (fun T => T.2.2) dL
  have m1 : bracketM.1.denote [x1, y1, x2, y2, x3, y3, b] = _ := congrArg Prod.fst dM
  have m2 : bracketM.2.1.denote [x1, y1, x2, y2, x3, y3, b] = _ := congrArg (fun T => T.2.1) dM
  have m3 : bracketM.2.2.denote [x1, y1, x2, y2, x3, y3, b] = _ := congrArg (fun T => T.2.2) dM
  rw [l1, m3, m1, l3] at e1
  rw [l2, m3, m2, l3] at e2
  exact ⟨eq_of_sub e1, eq_of_sub e2⟩

end facts

/-! ### No point of order two

For the P-256 `b`, `f(x) = x^3 - 3x + b` has no root modulo `p`: a root `r`
would satisfy `r^p = r` and `r^p = g(r)` with `g = x^p mod f`, and the
Bezout relation `u (g - x) + v f = 1` gives `1 = 0`. -/

section pow
variable {F : Type} [CommRing F]

def mulT (b : F) (c d : F × F × F) : F × F × F :=
  match c, d with
  | (c0, c1, c2), (d0, d1, d2) =>
    (c0 * d0 - b * (c1 * d2 + c2 * d1),
     c0 * d1 + c1 * d0 + 3 * (c1 * d2 + c2 * d1) - b * (c2 * d2),
     c0 * d2 + c1 * d1 + c2 * d0 + 3 * (c2 * d2))

def sqStep (b : F) (bit : Nat) (h : F × F × F) : F × F × F :=
  if bit = 1 then mulT b (mulT b h h) (0, 1, 0) else mulT b h h

/-- `x^e mod f`, for `e < 2^k`. -/
def pw (b : F) : Nat → Nat → F × F × F
  | 0, _ => (1, 0, 0)
  | k + 1, e => sqStep b (e % 2) (pw b k (e / 2))

def ev (r : F) (c : F × F × F) : F := c.1 + c.2.1 * r + c.2.2 * (r * r)

theorem ev_mulT (b r : F) (hr : r * r * r = 3 * r - b) (c d : F × F × F) :
    ev r (mulT b c d) = ev r c * ev r d := by
  obtain ⟨c0, c1, c2⟩ := c; obtain ⟨d0, d1, d2⟩ := d
  simp only [mulT, ev]
  grind

theorem ev_pw (b r : F) (hr : r * r * r = 3 * r - b) : ∀ k e, e < 2 ^ k → ev r (pw b k e) = r ^ e
  | 0, e, h => by
    have : e = 0 := by simp at h; omega
    subst this
    simp only [pw, ev, Semiring.pow_zero]
    grind
  | k + 1, e, h => by
    have ih := ev_pw b r hr k (e / 2) (by rw [Nat.pow_succ] at h; omega)
    have hpow : r ^ e = r ^ (e / 2) * r ^ (e / 2) * r ^ (e % 2) := by
      rw [← Semiring.pow_add, ← Semiring.pow_add]; congr 1; omega
    simp only [pw, sqStep]
    split
    · rename_i hb
      rw [ev_mulT b r hr, ev_mulT b r hr, ih, hpow, hb]
      simp only [ev, Semiring.pow_succ, Semiring.pow_zero]
      grind
    · rename_i hb
      have : e % 2 = 0 := by omega
      rw [ev_mulT b r hr, ih, hpow, this, Semiring.pow_zero]
      grind

theorem bezout_expand (r u0 u1 u2 h0 h1 h2 v0 v1 b : F) :
    (u0 + u1 * r + u2 * (r * r)) * (h0 + h1 * r + h2 * (r * r)) + (v0 + v1 * r) * (r * r * r - 3 * r + b) =
      (u0 * h0 + v0 * b) + (u0 * h1 + u1 * h0 - 3 * v0 + v1 * b) * r
        + (u0 * h2 + u1 * h1 + u2 * h0 - 3 * v1) * (r * r) + (u1 * h2 + u2 * h1 + v0) * (r * r * r)
        + (u2 * h2 + v1) * (r * r * r * r) := by
  grind

end pow

theorem fin_pow_self {q : Nat} [hq : OddPrime q] (r : Fin q) : r ^ q = r := by
  by_cases h : r = 0
  · subst h
    apply Fin.ext
    rw [Fin.val_pow]
    show 0 ^ q % q = 0 % q
    rw [Nat.zero_pow (by have := hq.odd; omega)]
  · have hi := fin_mul_inv h
    unfold finInv at hi
    have e : r ^ q = r ^ (q - 2) * r * r := by
      rw [← Fin.pow_succ, ← Fin.pow_succ]; congr 1; have := hq.odd; omega
    rw [e]
    grind

/-- The P-256 coefficient `b` in `Fin p`. -/
def bP : Fin p := toF p P256Protocol.curveB

def g0 : Fin p := 66434390973925144466073271287821796038003695194169110494110089305650096453661
def g1 : Fin p := 12402202686218762177567235911775779164004716598278868847786114277539554646092
def g2 : Fin p := 24678849118215552148312087830792888746041224110560601850711771001608500700145
def u0 : Fin p := 76626890310466861426869089647039036757962535851890885406097439786770458211455
def u1 : Fin p := 74462945259064871768191128030512052509059297803194871526163573358218695456204
def u2 : Fin p := 34768139465301476436978405170953382516735956999154666452188405812258086013549
def v0 : Fin p := 107286402702237026811154678719514266289498743974321057492273529440068429825344
def v1 : Fin p := 6389611969556882025875921584714237703390037729321797349080302270353162149340

/-- `x^p mod (x^3 - 3x + b)`. -/
theorem pw_bP : pw bP 256 p = (g0, g1, g2) := by decide +kernel

theorem bezout_0 : u0 * g0 + v0 * bP = 1 := by decide +kernel
theorem bezout_1 : u0 * (g1 - 1) + u1 * g0 - 3 * v0 + v1 * bP = 0 := by decide +kernel
theorem bezout_2 : u0 * g2 + u1 * (g1 - 1) + u2 * g0 - 3 * v1 = 0 := by decide +kernel
theorem bezout_3 : u1 * g2 + u2 * (g1 - 1) + v0 = 0 := by decide +kernel
theorem bezout_4 : u2 * g2 + v1 = 0 := by decide +kernel

theorem p_lt : p < 2 ^ 256 := by decide +kernel

theorem one_ne_zero_p : (1 : Fin p) ≠ 0 := by decide +kernel

/-- `x^3 - 3x + b` has no root modulo `p`: no P-256 point has `y = 0`. -/
theorem noRoot_p (r : Fin p) : r * r * r - 3 * r + bP ≠ 0 := by
  intro hr
  have hr' : r * r * r = 3 * r - bP := by grind
  have e1 := ev_pw bP r hr' 256 p p_lt
  rw [pw_bP, fin_pow_self] at e1
  simp only [ev] at e1
  have ex := bezout_expand r u0 u1 u2 g0 (g1 - 1) g2 v0 v1 bP
  rw [bezout_0, bezout_1, bezout_2, bezout_3, bezout_4, hr] at ex
  have z : g0 + (g1 - 1) * r + g2 * (r * r) = 0 := by grind
  rw [z] at ex
  simp only [Semiring.mul_zero, Semiring.zero_mul, Semiring.add_zero] at ex
  exact one_ne_zero_p ex.symm

/-! ### Single additions -/

section single
variable {F : Type} [Field F] [DecidableEq F]

def rep : Point F → F × F × F
  | none => (0, 1, 0)
  | some (x, y) => (x, y, 1)

omit [DecidableEq F] in
theorem ne_zero_of_noRoot {b : F} (noRoot : ∀ r : F, r * r * r - 3 * r + b ≠ 0)
    {x y : F} (h : y * y = x * x * x - 3 * x + b) : y ≠ 0 := by
  intro e; subst e; apply noRoot x; grind

omit [DecidableEq F] in
theorem mul_cancel {a x y : F} (ha : a ≠ 0) (h : a * x = a * y) : x = y := by
  have := Field.inv_mul_cancel ha
  grind

omit [DecidableEq F] in
theorem mul_ne {a c : F} (ha : a ≠ 0) (hc : a * c = 0) : c = 0 := by
  have := Field.inv_mul_cancel ha
  grind

omit [DecidableEq F] in
theorem tan_alg (two : (2 : F) ≠ 0) (x y X Y : F) (hy : y ≠ 0)
    (fX : X * (4 * y ^ 2) = ((3 * x ^ 2 - 3) ^ 2 - 8 * x * y ^ 2) * (8 * y ^ 3))
    (fY : Y * (8 * y ^ 3) =
      ((3 * x ^ 2 - 3) * (4 * x * y ^ 2 - ((3 * x ^ 2 - 3) ^ 2 - 8 * x * y ^ 2)) - 8 * y ^ 4) * (8 * y ^ 3)) :
    X = 8 * y ^ 3 * ((3 * x * x - 3) / (2 * y) * ((3 * x * x - 3) / (2 * y)) - 2 * x) ∧
    Y = 8 * y ^ 3 * ((3 * x * x - 3) / (2 * y) *
      (x - ((3 * x * x - 3) / (2 * y) * ((3 * x * x - 3) / (2 * y)) - 2 * x)) - y) := by
  have hi := Field.mul_inv_cancel (mul_ne_zero' two hy)
  rw [Field.div_eq_mul_inv]
  generalize (2 * y)⁻¹ = i at hi ⊢
  have eX : X = X * (2 * y * i) * (2 * y * i) := by rw [hi]; grind
  have eY : Y = Y * (2 * y * i) * (2 * y * i) * (2 * y * i) := by rw [hi]; grind
  constructor
  · rw [eX]
    have : X * (2 * y * i) * (2 * y * i) = (X * (4 * y ^ 2)) * (i * i) := by grind
    rw [this, fX]
    have h2 : (2 * y * i) * (2 * y * i) = 1 := by rw [hi]; grind
    grind
  · rw [eY]
    have : Y * (2 * y * i) * (2 * y * i) * (2 * y * i) = (Y * (8 * y ^ 3)) * (i * i * i) := by grind
    rw [this, fY]
    have h2 : (2 * y * i) * (2 * y * i) = 1 := by rw [hi]; grind
    have h3 : (2 * y * i) * (2 * y * i) * (2 * y * i) = 1 := by rw [hi]; grind
    grind

omit [DecidableEq F] in
theorem chord_alg (x1 y1 x2 y2 X Y Z : F) (d : x2 - x1 ≠ 0)
    (fX : X * (x2 - x1) ^ 2 = ((y2 - y1) ^ 2 - (x1 + x2) * (x2 - x1) ^ 2) * Z)
    (fY : Y * (x2 - x1) ^ 3 =
      ((y2 - y1) * (x1 * (x2 - x1) ^ 2 - ((y2 - y1) ^ 2 - (x1 + x2) * (x2 - x1) ^ 2)) - y1 * (x2 - x1) ^ 3) * Z) :
    X = Z * ((y2 - y1) / (x2 - x1) * ((y2 - y1) / (x2 - x1)) - x1 - x2) ∧
    Y = Z * ((y2 - y1) / (x2 - x1) * (x1 - ((y2 - y1) / (x2 - x1) * ((y2 - y1) / (x2 - x1)) - x1 - x2)) - y1) := by
  have hi := Field.mul_inv_cancel d
  rw [Field.div_eq_mul_inv]
  generalize (x2 - x1)⁻¹ = i at hi ⊢
  generalize x2 - x1 = e at hi fX fY ⊢
  have h2 : e * i * (e * i) = 1 := by rw [hi]; grind
  have h3 : e * i * (e * i) * (e * i) = 1 := by rw [hi]; grind
  constructor
  · have eX : X = (X * e ^ 2) * (i * i) := by
      have : X = X * (e * i * (e * i)) := by rw [h2]; grind
      rw [this]; grind
    rw [eX, fX]
    grind
  · have eY : Y = (Y * e ^ 3) * (i * i * i) := by
      have : Y = Y * (e * i * (e * i) * (e * i)) := by rw [h3]; grind
      rw [this]; grind
    rw [eY, fY]
    grind

omit [DecidableEq F] in
theorem chord_ne (x1 y1 x2 y2 : F) (d : x2 - x1 ≠ 0)
    (ydne : (-y2 - y1) / (x2 - x1) * (x1 - ((-y2 - y1) / (x2 - x1) * ((-y2 - y1) / (x2 - x1)) - x1 - x2)) - y1 ≠ 0) :
    (0 - (y1 + y2)) * ((x2 - x1) ^ 2 * x1 - (y1 + y2) ^ 2 + (x1 + x2) * (x2 - x1) ^ 2) - y1 * (x2 - x1) ^ 3 ≠ 0 := by
  intro z
  apply ydne
  have hi := Field.mul_inv_cancel d
  apply mul_ne (mul_ne_zero' d (mul_ne_zero' d d))
  rw [← z, Field.div_eq_mul_inv]
  generalize (x2 - x1)⁻¹ = i at hi ⊢
  generalize x2 - x1 = e at hi ⊢
  have h2 : e * i * (e * i) = 1 := by rw [hi]; grind
  grind

omit [DecidableEq F] in
theorem inv_ne (two : (2 : F) ≠ 0) (x y : F) (hy : y ≠ 0)
    (ytne : (3 * x * x - 3) / (2 * y) * (x - ((3 * x * x - 3) / (2 * y) * ((3 * x * x - 3) / (2 * y)) - 2 * x))
      - y ≠ 0) :
    (3 * x ^ 2 - 3) * (4 * x * y ^ 2 - ((3 * x ^ 2 - 3) ^ 2 - 8 * x * y ^ 2)) - 8 * y ^ 4 ≠ 0 := by
  intro z
  apply ytne
  have tyne := mul_ne_zero' two hy
  have hi := Field.mul_inv_cancel tyne
  apply mul_ne (mul_ne_zero' tyne (mul_ne_zero' tyne tyne))
  rw [← z, Field.div_eq_mul_inv]
  generalize (2 * y)⁻¹ = i at hi ⊢
  have h2 : 2 * y * i * (2 * y * i) = 1 := by rw [hi]; grind
  grind

/-- One projective addition of curve points is a nonzero multiple of `rep` of their `addSpec` sum. -/
theorem addC_rep (two : (2 : F) ≠ 0) (b : F) (noRoot : ∀ r : F, r * r * r - 3 * r + b ≠ 0)
    (P Q : Point F) (hP : OnCurve b P) (hQ : OnCurve b Q) :
    ∃ s : F, s ≠ 0 ∧ addC b (rep P) (rep Q) = smul s (rep (addSpec P Q)) := by
  match P, Q with
  | none, none =>
    refine ⟨1, fun e => Field.zero_ne_one e.symm, ?_⟩
    simp only [rep, addSpec, addC, smul, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> grind
  | none, some (x2, y2) =>
    refine ⟨y2, ne_zero_of_noRoot noRoot hQ, ?_⟩
    simp only [rep, addSpec, addC, smul, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> grind
  | some (x1, y1), none =>
    refine ⟨y1, ne_zero_of_noRoot noRoot hP, ?_⟩
    simp only [rep, addSpec, addC, smul, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> grind
  | some (x1, y1), some (x2, y2) =>
    have y1ne := ne_zero_of_noRoot noRoot hP
    simp only [OnCurve] at hP hQ
    have c1 : y1 * y1 = x1 ^ 3 - 3 * x1 + b := by grind
    have c2 : y2 * y2 = x2 ^ 3 - 3 * x2 + b := by grind
    by_cases hx : x1 = x2
    · subst hx
      by_cases hy : y1 = y2 ∧ y1 ≠ 0
      · -- tangent
        obtain ⟨rfl, -⟩ := hy
        obtain ⟨fX, fY, fZ⟩ := tan_facts b x1 y1 c1
        have t8 : (8 : F) ≠ 0 := by
          have := mul_ne_zero' two (mul_ne_zero' two two)
          intro e; apply this; grind
        have y3ne : 8 * y1 ^ 3 ≠ 0 := by
          have := mul_ne_zero' t8 (mul_ne_zero' (mul_ne_zero' y1ne y1ne) y1ne)
          intro e; apply this; grind
        refine ⟨8 * y1 ^ 3, y3ne, ?_⟩
        simp only [rep, addSpec, ite_true, true_and, if_pos y1ne]
        generalize addC b (x1, y1, 1) (x1, y1, 1) = C at fX fY fZ ⊢
        obtain ⟨X, Y, Z⟩ := C
        simp only at fX fY fZ
        subst fZ
        obtain ⟨hX, hY⟩ := tan_alg two x1 y1 X Y y1ne fX fY
        simp only [smul, Prod.mk.injEq]
        exact ⟨hX, hY, (Semiring.mul_one _).symm⟩
      · -- a point and its negative
        have hneg : y2 = -y1 := by
          have : (y2 - y1) * (y2 + y1) = 0 := by grind
          by_cases e : y2 - y1 = 0
          · exfalso; apply hy; exact ⟨by grind, y1ne⟩
          · have := mul_ne e this; grind
        subst hneg
        obtain ⟨fX, fY, fZ⟩ := inv_facts b x1 y1 c1
        -- the double of `(x1, y1)` is a curve point with `y ≠ 0`
        have hd := addSpec_closed two b (some (x1, y1)) (some (x1, y1)) hP hP
        simp only [addSpec, ite_true, true_and, if_pos y1ne] at hd
        have ytne := inv_ne two x1 y1 y1ne (ne_zero_of_noRoot noRoot hd)
        refine ⟨_, ytne, ?_⟩
        have hy' : ¬(y1 = -y1 ∧ y1 ≠ 0) := hy
        simp only [rep, addSpec, ite_true, if_neg hy']
        generalize addC b (x1, y1, 1) (x1, -y1, 1) = C at fX fY fZ ⊢
        obtain ⟨X, Y, Z⟩ := C
        simp only at fX fY fZ
        subst fX fY fZ
        simp only [smul, Prod.mk.injEq]
        refine ⟨?_, ?_, ?_⟩ <;> grind
    · -- chord
      have d : x2 - x1 ≠ 0 := sub_ne_zero_of_ne' (Ne.symm hx)
      obtain ⟨fX, fY, fZ⟩ := chord_facts b x1 y1 x2 y2 c1 c2
      -- the difference of the two points is a curve point with `y ≠ 0`
      have hQ' : OnCurve b (some (x2, -y2)) := by simp only [OnCurve]; grind
      have hd := addSpec_closed two b (some (x1, y1)) (some (x2, -y2)) hP hQ'
      simp only [addSpec, if_neg hx] at hd
      have sne := chord_ne x1 y1 x2 y2 d (ne_zero_of_noRoot noRoot hd)
      refine ⟨_, sne, ?_⟩
      simp only [rep, addSpec, if_neg hx]
      generalize addC b (x1, y1, 1) (x2, y2, 1) = C at fX fY fZ ⊢
      obtain ⟨X, Y, Z⟩ := C
      simp only at fX fY fZ
      subst fZ
      obtain ⟨hX, hY⟩ := chord_alg x1 y1 x2 y2 X Y _ d fX fY
      simp only [smul, Prod.mk.injEq]
      exact ⟨hX, hY, (Semiring.mul_one _).symm⟩

omit [DecidableEq F] in
/-- Two nonzero multiples of `rep` with proportional coordinates come from the same point. -/
theorem eq_of_cross (X Y : Point F) (l m : F) (hl : l ≠ 0) (hm : m ≠ 0)
    (e1 : (smul l (rep X)).1 * (smul m (rep Y)).2.2 = (smul m (rep Y)).1 * (smul l (rep X)).2.2)
    (e2 : (smul l (rep X)).2.1 * (smul m (rep Y)).2.2 = (smul m (rep Y)).2.1 * (smul l (rep X)).2.2) :
    X = Y := by
  have lm := mul_ne_zero' hl hm
  match X, Y with
  | none, none => rfl
  | none, some (x, y) =>
    simp only [rep, smul] at e2
    exact absurd (by grind) lm
  | some (x, y), none =>
    simp only [rep, smul] at e2
    exact absurd (by grind) lm
  | some (x, y), some (x', y') =>
    simp only [rep, smul] at e1 e2
    have ex : x = x' := mul_cancel lm (by grind)
    have ey : y = y' := mul_cancel lm (by grind)
    rw [ex, ey]

theorem addSpec_none_right (X : Point F) : addSpec X none = X := by
  cases X <;> rfl

/-- `addSpec` is associative on the curve when `x^3 - 3x + b` has no root. -/
theorem curveAssoc_of_noRoot (two : (2 : F) ≠ 0) (b : F) (noRoot : ∀ r : F, r * r * r - 3 * r + b ≠ 0) :
    CurveAssoc b := by
  intro P Q R hP hQ hR
  match P, Q, R with
  | none, _, _ => rfl
  | some _, none, _ => rfl
  | some a, some c, none =>
    rw [addSpec_none_right, addSpec_none_right]
  | some (x1, y1), some (x2, y2), some (x3, y3) =>
    have hPQ := addSpec_closed two b _ _ hP hQ
    have hQR := addSpec_closed two b _ _ hQ hR
    obtain ⟨s, sne, hs⟩ := addC_rep two b noRoot _ _ hP hQ
    obtain ⟨t, tne, ht⟩ := addC_rep two b noRoot _ _ hPQ hR
    obtain ⟨s', sne', hs'⟩ := addC_rep two b noRoot _ _ hQ hR
    obtain ⟨t', tne', ht'⟩ := addC_rep two b noRoot _ _ hP hQR
    have hL : addC b (addC b (x1, y1, 1) (x2, y2, 1)) (x3, y3, 1) =
        smul (s * s * t) (rep (addSpec (addSpec (some (x1, y1)) (some (x2, y2))) (some (x3, y3)))) := by
      have : addC b (x1, y1, 1) (x2, y2, 1) = smul s (rep (addSpec (some (x1, y1)) (some (x2, y2)))) := hs
      rw [this, addC_smul_left]
      have : addC b (rep (addSpec (some (x1, y1)) (some (x2, y2)))) (x3, y3, 1) = _ := ht
      rw [this, smul_smul]
    have hM : addC b (x1, y1, 1) (addC b (x2, y2, 1) (x3, y3, 1)) =
        smul (s' * s' * t') (rep (addSpec (some (x1, y1)) (addSpec (some (x2, y2)) (some (x3, y3))))) := by
      have : addC b (x2, y2, 1) (x3, y3, 1) = smul s' (rep (addSpec (some (x2, y2)) (some (x3, y3)))) := hs'
      rw [this, addC_smul_right]
      have : addC b (x1, y1, 1) (rep (addSpec (some (x2, y2)) (some (x3, y3)))) = _ := ht'
      rw [this, smul_smul]
    simp only [OnCurve] at hP hQ hR
    have c1 : y1 * y1 = x1 ^ 3 - 3 * x1 + b := by grind
    have c2 : y2 * y2 = x2 ^ 3 - 3 * x2 + b := by grind
    have c3 : y3 * y3 = x3 ^ 3 - 3 * x3 + b := by grind
    obtain ⟨e1, e2⟩ := cross_facts b x1 y1 x2 y2 x3 y3 c1 c2 c3
    rw [hL, hM] at e1 e2
    exact eq_of_cross _ _ _ _ (mul_ne_zero' (mul_ne_zero' sne sne) tne)
      (mul_ne_zero' (mul_ne_zero' sne' sne') tne') e1 e2

end single

/-! ### P-256 -/

/-- Associativity of the chord-and-tangent sum on P-256, with no hypothesis. -/
theorem curveAssoc : CurveAssoc bP :=
  curveAssoc_of_noRoot two_ne_zero_p bP noRoot_p

/-- The P-256 points with `addSpec` form a commutative monoid. -/
theorem curveLaw_p : CommMonoidLawOn (Point (Fin p)) (OnCurve bP) addSpec none :=
  curveLaw two_ne_zero_p bP curveAssoc

/-- `scalar_multiply` on a representation of a P-256 point `a` represents
`(bytesValue scalar) • a`. -/
theorem scalar_multiply_correct_curve
    (base : Jacobian (Fin p)) (a : Point (Fin p)) (ha : OnCurve bP a) (hb : Represents base a)
    (scalar : List Nat) (octets : ∀ o ∈ scalar, o < 256) :
    Represents (ladder base (scalarBits scalar)) (nsmul addSpec none a (bytesValue scalar)) :=
  scalar_multiply_correct_p bP curveAssoc base a ha hb scalar octets

end NetCrypto.P256Group

#print axioms NetCrypto.P256Group.curveAssoc
#print axioms NetCrypto.P256Group.curveLaw_p
#print axioms NetCrypto.P256Group.scalar_multiply_correct_curve
