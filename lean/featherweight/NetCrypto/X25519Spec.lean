/-!
# X25519 (RFC 7748 §5), the specification model

Written from RFC 7748 §5 alone, following its Python-like pseudocode:

* `decodeLittleEndian` sums `b[i] << 8 i` over the 32 octets;
* `decodeUCoordinate` masks the most significant bit of the last octet
  (`bits = 255`) and decodes; the ladder works modulo `p`, so a
  non-canonical `u` in `[p, 2^255)` is taken modulo `p`;
* `encodeUCoordinate` writes `u mod p` as 32 little-endian octets;
* `decodeScalar25519` clamps: `k[0] &= 248`, `k[31] &= 127`,
  `k[31] |= 64`;
* the Montgomery ladder runs `t` from `bits - 1 = 254` down to `0` with
  `a24 = 121665` and returns `x_2 * z_2^(p - 2)`.

`cswap(swap, a, b)` is the conditional swap the RFC defines: `(b, a)` when
`swap = 1`, `(a, b)` when `swap = 0` (its mask formula is one constant-time
way to compute it). `fpow` is square-and-multiply; `fpow_eq` shows it is the
power `x ^ e`, so `z_2^(p - 2)` is the field power.
-/
namespace NetCrypto.X25519Spec

/-- The field prime `p = 2^255 - 19`. -/
def p : Nat := 2 ^ 255 - 19

instance : NeZero p := ⟨by decide⟩

/-- `GF(p)`. -/
abbrev F := Fin p

/-- Square-and-multiply, `fuel` steps. -/
def powAux : Nat → F → Nat → F → F
  | 0, _, _, acc => acc
  | fuel + 1, b, e, acc =>
    if e = 0 then acc else powAux fuel (b * b) (e / 2) (if e % 2 = 1 then acc * b else acc)

/-- `x ^ e` in `GF(p)`. -/
def fpow (x : F) (e : Nat) : F := powAux e x e 1

/-- `bits = 255`. -/
def bits : Nat := 255

/-- `a24 = 121665` (for curve25519). -/
def a24 : F := 121665

/-- `decodeLittleEndian(b, 255)`: `sum(b[i] << 8*i for i in range(32))`. -/
def decodeLittleEndian (b : List Nat) : Nat :=
  ((List.range ((bits + 7) / 8)).map (fun i => b.getD i 0 <<< (8 * i))).sum

/-- `decodeUCoordinate(u, 255)`: clear the top bit of the last octet, decode. -/
def decodeUCoordinate (u : List Nat) : Nat :=
  decodeLittleEndian (u.set (u.length - 1) (u.getD (u.length - 1) 0 &&& ((1 <<< (bits % 8)) - 1)))

/-- `encodeUCoordinate(u, 255)`: `u mod p` as 32 little-endian octets. -/
def encodeUCoordinate (u : Nat) : List Nat :=
  (List.range ((bits + 7) / 8)).map (fun i => ((u % p) >>> (8 * i)) &&& 0xff)

/-- `decodeScalar25519(k)`. -/
def decodeScalar25519 (k : List Nat) : Nat :=
  let k := k.set 0 (k.getD 0 0 &&& 248)
  let k := k.set 31 (k.getD 31 0 &&& 127)
  let k := k.set 31 (k.getD 31 0 ||| 64)
  decodeLittleEndian k

/-- `cswap(swap, a, b)`. -/
def cswap (swap : Nat) (a b : F) : F × F := if swap = 1 then (b, a) else (a, b)

/-- The ladder state `(x_2, z_2, x_3, z_3, swap)`. -/
structure State where
  x2 : F
  z2 : F
  x3 : F
  z3 : F
  swap : Nat

/-- One iteration of the ladder loop, for bit `t` of `k`. -/
def ladderStep (k : Nat) (x1 : F) (s : State) (t : Nat) : State :=
  let kt := (k >>> t) &&& 1
  let swap := s.swap ^^^ kt
  let (x2, x3) := cswap swap s.x2 s.x3
  let (z2, z3) := cswap swap s.z2 s.z3
  let swap := kt
  let A := x2 + z2
  let AA := A * A
  let B := x2 - z2
  let BB := B * B
  let E := AA - BB
  let C := x3 + z3
  let D := x3 - z3
  let DA := D * A
  let CB := C * B
  let x3 := (DA + CB) * (DA + CB)
  let z3 := x1 * ((DA - CB) * (DA - CB))
  let x2 := AA * BB
  let z2 := E * (AA + a24 * E)
  ⟨x2, z2, x3, z3, swap⟩

/-- The bits `t = bits - 1` down to `0`. -/
def ladderBits : List Nat := (List.range bits).reverse

/-- The ladder on the decoded scalar `k` and coordinate `u`: `x_2 * z_2^(p - 2)`. -/
def ladder (k : Nat) (u : Nat) : F :=
  let x1 : F := Fin.ofNat p u
  let s := ladderBits.foldl (ladderStep k x1) ⟨1, 0, x1, 1, 0⟩
  let (x2, _) := cswap s.swap s.x2 s.x3
  let (z2, _) := cswap s.swap s.z2 s.z3
  x2 * fpow z2 (p - 2)

/-- `X25519(k, u)`. -/
def x25519 (k u : List Nat) : List Nat :=
  encodeUCoordinate (ladder (decodeScalar25519 k) (decodeUCoordinate u)).val

/-- §4.1: the base point `u = 9`. -/
def basePoint : List Nat := 9 :: List.replicate 31 0

/-! ### Power -/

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

theorem fpow_eq (x : F) (e : Nat) : fpow x e = x ^ e := by
  rw [fpow, powAux_eq _ _ _ _ (Nat.le_refl e), Lean.Grind.Semiring.one_mul]

end NetCrypto.X25519Spec
