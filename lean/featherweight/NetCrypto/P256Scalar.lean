import NetCrypto.P256Points

/-!
`scalar_multiply` of `standard_source/NetP256/net_p256.brava`.

The implementation reads each octet of the big-endian scalar from its
most significant bit, doubles the accumulator, adds the base, and keeps
the sum when the bit is set. The accumulator starts at infinity
`(1, 1, 0)`. `ladder_represents` shows that the Jacobian loop follows
the same schedule on affine points. `ladderSpec_eq_nsmul` shows that the
schedule computes the scalar multiple in any commutative monoid, so it
applies to the P-256 group under the standard assumption that the
chord-and-tangent sum is an abelian group law on the curve points.
-/
namespace NetCrypto.P256Scalar

open Lean.Grind
open NetCrypto.P256Points

/-- `bit_and(shift_right(octet, 7 - i), 1)` for `i in 0..7`. -/
def octetBits (octet : Nat) : List Bool :=
  (List.range 8).map fun i => (octet >>> (7 - i)) &&& 1 == 1

def scalarBits (scalar : List Nat) : List Bool := scalar.flatMap octetBits

/-- Unsigned big-endian value of the octets. -/
def bytesValue (bytes : List Nat) : Nat := bytes.foldl (fun v b => 256 * v + b) 0

def bitsValue (bits : List Bool) : Nat := bits.foldl (fun v b => 2 * v + if b then 1 else 0) 0

theorem bitsFold_shift (bits : List Bool) (v : Nat) :
    bits.foldl (fun v b => 2 * v + if b then 1 else 0) v =
      2 ^ bits.length * v + bitsValue bits := by
  induction bits generalizing v with
  | nil => simp [bitsValue]
  | cons b rest ih =>
    simp only [List.foldl_cons, bitsValue, List.length_cons]
    rw [ih, ih (2 * 0 + if b then 1 else 0)]
    rw [Nat.pow_succ]
    cases b <;> simp <;> grind

theorem octetBits_value : ∀ octet, octet < 256 → bitsValue (octetBits octet) = octet := by
  decide +kernel

theorem octetBits_length (octet : Nat) : (octetBits octet).length = 8 := by
  simp [octetBits]

theorem scalarBits_value (bytes : List Nat) (small : ∀ b ∈ bytes, b < 256) :
    bitsValue (scalarBits bytes) = bytesValue bytes := by
  have general : ∀ (bs : List Nat), (∀ b ∈ bs, b < 256) → ∀ v,
      (scalarBits bs).foldl (fun v b => 2 * v + if b then 1 else 0) v =
        bs.foldl (fun v b => 256 * v + b) v := by
    intro bs
    induction bs with
    | nil => intro _ v; simp [scalarBits]
    | cons b rest ih =>
      intro hs v
      simp only [scalarBits, List.flatMap_cons, List.foldl_append, List.foldl_cons]
      rw [bitsFold_shift (octetBits b) v, octetBits_length, octetBits_value b (hs b (by simp))]
      have shift : 2 ^ 8 * v + b = 256 * v + b := by omega
      rw [shift]
      exact ih (fun x hx => hs x (by simp [hx])) _
  exact general bytes small 0

/-! ### The Jacobian loop follows the affine schedule -/

variable {F : Type} [Field F] [DecidableEq F]

/-- One step of the loop body: `doubled`, `added`, then `choose_point`. -/
def ladderStep (base : Jacobian F) (result : Jacobian F) (bit : Bool) : Jacobian F :=
  let doubled := double result
  let added := add doubled base
  choose doubled added bit

/-- `scalar_multiply`: the accumulator starts at `(one, one, zero)`. -/
def ladder (base : Jacobian F) (bits : List Bool) : Jacobian F :=
  bits.foldl (ladderStep base) ⟨1, 1, 0⟩

def ladderSpec (p : Point F) (bits : List Bool) : Point F :=
  bits.foldl (fun acc bit => if bit then addSpec (addSpec acc acc) p else addSpec acc acc) none

theorem ladder_represents (two : (2 : F) ≠ 0) (base : Jacobian F) (p : Point F)
    (hb : Represents base p) (bits : List Bool) :
    Represents (ladder base bits) (ladderSpec p bits) := by
  have general : ∀ (r : Jacobian F) (acc : Point F), Represents r acc →
      Represents (bits.foldl (ladderStep base) r)
        (bits.foldl (fun acc bit => if bit then addSpec (addSpec acc acc) p else addSpec acc acc) acc) := by
    induction bits with
    | nil => intro r acc h; exact h
    | cons bit rest ih =>
      intro r acc h
      simp only [List.foldl_cons]
      apply ih
      have hd := double_represents two r acc h
      have ha := add_represents two (double r) base _ _ hd hb
      have hc := choose_represents _ _ _ _ bit hd ha
      simp only [ladderStep]
      cases bit <;> simpa using hc
  exact general _ none (by simp [Represents])

/-! ### The schedule computes the scalar multiple -/

/-- A commutative monoid on the elements of `G` that satisfy `S`, written
with an explicit operation. The chord-and-tangent sum is associative only
on the curve, so the law is stated on a subset. -/
structure CommMonoidLawOn (G : Type) (S : G → Prop) (op : G → G → G) (zero : G) : Prop where
  closed : ∀ a b, S a → S b → S (op a b)
  zero_mem : S zero
  assoc : ∀ a b c, S a → S b → S c → op (op a b) c = op a (op b c)
  comm : ∀ a b, S a → S b → op a b = op b a
  zero_op : ∀ a, S a → op zero a = a

def nsmul {G : Type} (op : G → G → G) (zero : G) (p : G) : Nat → G
  | 0 => zero
  | k + 1 => op (nsmul op zero p k) p

section
variable {G : Type} {S : G → Prop} {op : G → G → G} {zero : G}

theorem nsmul_mem (law : CommMonoidLawOn G S op zero) {p : G} (hp : S p) :
    ∀ k, S (nsmul op zero p k)
  | 0 => law.zero_mem
  | k + 1 => law.closed _ _ (nsmul_mem law hp k) hp

theorem nsmul_add (law : CommMonoidLawOn G S op zero) {p : G} (hp : S p) (a : Nat) :
    ∀ b, nsmul op zero p (a + b) = op (nsmul op zero p a) (nsmul op zero p b)
  | 0 => by
    simp only [Nat.add_zero, nsmul]
    rw [law.comm _ _ (nsmul_mem law hp a) law.zero_mem, law.zero_op _ (nsmul_mem law hp a)]
  | b + 1 => by
    rw [← Nat.add_assoc]
    simp only [nsmul]
    rw [nsmul_add law hp a b, law.assoc _ _ _ (nsmul_mem law hp a) (nsmul_mem law hp b) hp]

theorem ladderGeneric_eq (law : CommMonoidLawOn G S op zero) {p : G} (hp : S p)
    (bits : List Bool) : ∀ (k : Nat),
    bits.foldl (fun acc bit => if bit then op (op acc acc) p else op acc acc) (nsmul op zero p k) =
      nsmul op zero p (bits.foldl (fun v b => 2 * v + if b then 1 else 0) k) := by
  induction bits with
  | nil => intro k; rfl
  | cons bit rest ih =>
    intro k
    simp only [List.foldl_cons]
    rw [← ih]
    congr 1
    have twice : op (nsmul op zero p k) (nsmul op zero p k) = nsmul op zero p (2 * k) := by
      rw [Nat.two_mul, nsmul_add law hp]
    cases bit
    · simp [twice]
    · simp only [ite_true]
      rw [twice]
      rfl

end

/-- Under the group law on a set `S` holding `p`, the schedule gives
`(bitsValue bits) • p`. -/
theorem ladderSpec_eq_nsmul {S : Point F → Prop} (law : CommMonoidLawOn (Point F) S addSpec none)
    (p : Point F) (hp : S p) (bits : List Bool) :
    ladderSpec p bits = nsmul addSpec none p (bitsValue bits) := by
  have := ladderGeneric_eq law hp bits 0
  simpa [ladderSpec, nsmul, bitsValue] using this

/-- `scalar_multiply` on a representation of `p` and a big-endian scalar
represents `(bytesValue scalar) • p`. -/
theorem scalar_multiply_correct (two : (2 : F) ≠ 0) {S : Point F → Prop}
    (law : CommMonoidLawOn (Point F) S addSpec none)
    (base : Jacobian F) (p : Point F) (hp : S p) (hb : Represents base p)
    (scalar : List Nat) (octets : ∀ b ∈ scalar, b < 256) :
    Represents (ladder base (scalarBits scalar)) (nsmul addSpec none p (bytesValue scalar)) := by
  rw [← scalarBits_value scalar octets, ← ladderSpec_eq_nsmul law p hp]
  exact ladder_represents two base p hb _

end NetCrypto.P256Scalar
