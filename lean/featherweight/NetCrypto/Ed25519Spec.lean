import NetCrypto.Sha512Spec

/-!
# Ed25519 verification (RFC 8032), the specification model

Written from RFC 8032 §5.1 (parameters, encoding, decoding, addition)
and §5.1.7 (verification), with the arithmetic of the RFC's own §6
reference code: `modp_inv` is `pow(x, p - 2, p)`, `recover_x` and
`point_decompress` decode a point, `point_add` adds two points in
extended coordinates `(X, Y, Z, T)` (also for doubling, as §6 does),
`point_mul` is the double-and-add loop of §6 and `point_equal` compares
`X/Z` and `Y/Z` by cross-multiplication. Field elements are `Fin p`.

`fpow` is Python's three-argument `pow`, square-and-multiply from the
least significant bit; `fpow_eq` shows it is the power `x ^ e`.

Verification follows §5.1.7: decode `R` (the first 32 octets of the
signature), the integer `S` (the last 32, rejected unless `S < L`) and the
public key `A`; `k` is the SHA-512 digest of `R ‖ A ‖ M` read as an
unreduced little-endian integer; accept when
`[8][S]B = [8]R + [8][k]A`, every scalar multiple (`[8]` included)
computed by §6 `point_mul`.
-/
namespace NetCrypto.Ed25519Spec

/-- §5.1: the field prime `p = 2^255 - 19`. -/
def p : Nat := 2 ^ 255 - 19

instance : NeZero p := ⟨by decide⟩

/-- The field `GF(p)`. -/
abbrev F := Fin p

/-- Square-and-multiply (Python's `pow(b, e, p)`), `fuel` steps. -/
def powAux : Nat → F → Nat → F → F
  | 0, _, _, acc => acc
  | fuel + 1, b, e, acc =>
    if e = 0 then acc else powAux fuel (b * b) (e / 2) (if e % 2 = 1 then acc * b else acc)

/-- `pow(x, e, p)`. -/
def fpow (x : F) (e : Nat) : F := powAux e x e 1

/-- §6 `modp_inv`. -/
def inv (x : F) : F := fpow x (p - 2)

/-- §5.1: `d = -121665 / 121666`. -/
def d : F := -121665 * inv 121666

/-- §6 `modp_sqrt_m1 = pow(2, (p - 1) // 4, p)`. -/
def sqrtM1 : F := fpow 2 ((p - 1) / 4)

/-- §5.1: the order `L` of the base point. -/
def L : Nat := 2 ^ 252 + 27742317777372353535851937790883648493

/-- A point in extended homogeneous coordinates `(X, Y, Z, T)`, `x = X/Z`,
`y = Y/Z`, `x y = T/Z`. -/
structure Point where
  x : F
  y : F
  z : F
  t : F
deriving DecidableEq, Inhabited

/-- §6 `point_add` (§5.1.4). -/
def pointAdd (P Q : Point) : Point :=
  let A := (P.y - P.x) * (Q.y - Q.x)
  let B := (P.y + P.x) * (Q.y + Q.x)
  let C := 2 * P.t * Q.t * d
  let D := 2 * P.z * Q.z
  let E := B - A
  let F := D - C
  let G := D + C
  let H := B + A
  ⟨E * F, G * H, F * G, E * H⟩

/-- The neutral element `(0, 1, 1, 0)`. -/
def identity : Point := ⟨0, 1, 1, 0⟩

/-- The loop of §6 `point_mul`, `fuel` iterations. -/
def pointMulAux : Nat → Nat → Point → Point → Point
  | 0, _, _, Q => Q
  | fuel + 1, s, P, Q =>
    if s = 0 then Q else pointMulAux fuel (s / 2) (pointAdd P P) (if s % 2 = 1 then pointAdd Q P else Q)

/-- §6 `point_mul(s, P)` (the loop runs at most `s` times). -/
def pointMul (s : Nat) (P : Point) : Point := pointMulAux s s P identity

/-- Doubling, `point_add(P, P)` as in §6. -/
def double (P : Point) : Point := pointAdd P P

/-- Three doublings (Brava's `cofactor`); `Ed25519Group.pointMul_eight` proves it
the same point as `pointMul 8`. -/
def mul8 (P : Point) : Point := double (double (double P))

/-- §6 `point_equal`. -/
def pointEqual (P Q : Point) : Bool :=
  decide (P.x * Q.z - Q.x * P.z = 0) && decide (P.y * Q.z - Q.y * P.z = 0)

/-- A little-endian octet string as an integer (§5.1.2). -/
def fromLE : List Nat → Nat
  | [] => 0
  | b :: bs => b + 256 * fromLE bs

/-- §6 `recover_x` (§5.1.3 steps 2-4). -/
def recoverX (y : Nat) (sign : Nat) : Option F :=
  if y ≥ p then none else
  let y : F := Fin.ofNat p y
  let x2 := (y * y - 1) * inv (d * y * y + 1)
  if x2 = 0 then (if sign = 1 then none else some 0) else
  let x := fpow x2 ((p + 3) / 8)
  let x := if x * x - x2 ≠ 0 then x * sqrtM1 else x
  if x * x - x2 ≠ 0 then none else
  some (if x.val % 2 ≠ sign then -x else x)

/-- §6 `point_decompress` (§5.1.3). -/
def decompress (s : List Nat) : Option Point :=
  if s.length ≠ 32 then none else
  let y := fromLE s
  let sign := y / 2 ^ 255
  let y := y % 2 ^ 255
  match recoverX y sign with
  | none => none
  | some x => some ⟨x, Fin.ofNat p y, 1, x * Fin.ofNat p y⟩

/-- §6: the base point `B`, `y = 4/5` and `x` positive (even). -/
def B : Point :=
  let y : F := 4 * inv 5
  let x := (recoverX y.val 0).getD 0
  ⟨x, y, 1, x * y⟩

/-- §5.1.7, verification of `sig` on message `M` under the encoded public
key `pk` (the octets are numbers below 256). -/
def verify (pk M sig : List Nat) : Bool :=
  if pk.length ≠ 32 ∨ sig.length ≠ 64 then false else
  let Rs := sig.take 32
  let S := fromLE (sig.drop 32)
  match decompress Rs, decompress pk with
  | some R, some A =>
    if S ≥ L then false else
    let k := fromLE (Sha512Spec.sha512 (Rs ++ pk ++ M))
    pointEqual (pointMul 8 (pointMul S B)) (pointAdd (pointMul 8 R) (pointMul 8 (pointMul k A)))
  | _, _ => false

/-! ### `fpow` is the power -/

theorem pow_two_mul (b : F) : ∀ n : Nat, (b * b) ^ n = b ^ (2 * n) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Lean.Grind.Semiring.pow_succ, ih, show 2 * (n + 1) = 2 * n + 1 + 1 by omega,
      Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.mul_assoc]

theorem powAux_eq : ∀ (fuel : Nat) (b : F) (e : Nat) (acc : F), e ≤ fuel → powAux fuel b e acc = acc * b ^ e := by
  intro fuel
  induction fuel with
  | zero =>
    intro b e acc h
    rw [show e = 0 by omega, Lean.Grind.Semiring.pow_zero, Lean.Grind.Semiring.mul_one]; rfl
  | succ fuel ih =>
    intro b e acc h
    unfold powAux
    by_cases e0 : e = 0
    · rw [if_pos e0, e0, Lean.Grind.Semiring.pow_zero, Lean.Grind.Semiring.mul_one]
    · rw [if_neg e0, ih _ _ _ (by omega), pow_two_mul]
      have split : e = 2 * (e / 2) + e % 2 := by omega
      conv => rhs; rw [split]
      rw [Lean.Grind.Semiring.pow_add]
      by_cases odd : e % 2 = 1
      · rw [if_pos odd, odd, Lean.Grind.Semiring.pow_one, Lean.Grind.Semiring.mul_assoc,
          Lean.Grind.CommSemiring.mul_comm b]
      · rw [if_neg odd, show e % 2 = 0 by omega, Lean.Grind.Semiring.pow_zero, Lean.Grind.Semiring.mul_one]

/-- `pow(x, e, p)` is `x ^ e`. -/
theorem fpow_eq (x : F) (e : Nat) : fpow x e = x ^ e := by
  rw [fpow, powAux_eq _ _ _ _ (Nat.le_refl e), Lean.Grind.Semiring.one_mul]

/-! ### Constants -/

theorem p_eq : p = 57896044618658097711785492504343953926634992332820282019728792003956564819949 := by decide

/-- The RFC 8032 §5.1 value of `d`. -/
theorem d_val : d.val = 37095705934669439343138083508754565189542113879843219016388785533085940283555 := by
  decide +kernel

/-- `sqrt(-1)`: its square is `-1`. -/
theorem sqrtM1_sq : sqrtM1 * sqrtM1 = -1 := by decide +kernel

/-- The RFC 8032 §5.1 base point coordinates. -/
theorem B_val : B.x.val = 15112221349535400772501151409588531511454012693041857206046113283949847762202 ∧
    B.y.val = 46316835694926478169428394003475163141307993866256225615783033603165251855960 ∧ B.z = 1 := by
  decide +kernel

end NetCrypto.Ed25519Spec
