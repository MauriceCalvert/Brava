import NetCrypto.Field25519Carry

/-!
The public, fixed squaring schedule in Field25519.field_inverse.
The statement over a semiring identifies the computed power. Inverting
a nonzero residue also requires the field property.
-/
namespace NetCrypto.Field25519Power

open Lean.Grind

open NetCrypto.Field25519 (fieldBits prime)
def octetBits : Nat := 8
def lowExponent : Nat := 0xEB

def inverseBits : List Bool :=
  (List.range fieldBits).map fun step =>
    let bit := fieldBits - 1 - step
    decide (octetBits ≤ bit) || lowExponent.testBit bit

def exponentAfter (bits : List Bool) (initial : Nat) : Nat :=
  bits.foldl (fun exponent bit => 2 * exponent + bit.toNat) initial

def powerAfter [Semiring R] (base : R) (bits : List Bool) (initial : R) : R :=
  bits.foldl (fun result bit => if bit then result * result * base else result * result) initial

theorem powerAfter_eq [Semiring R] (base : R) (bits : List Bool) (initial : Nat) :
    powerAfter base bits (base ^ initial) = base ^ exponentAfter bits initial := by
  induction bits generalizing initial with
  | nil => rfl
  | cons bit tail ih =>
    unfold powerAfter exponentAfter
    simp only [List.foldl_cons]
    change powerAfter base tail (if bit then base ^ initial * base ^ initial * base
      else base ^ initial * base ^ initial) = base ^ exponentAfter tail (2 * initial + bit.toNat)
    have nextPower : (if bit then base ^ initial * base ^ initial * base else base ^ initial * base ^ initial) =
        base ^ (2 * initial + bit.toNat) := by
      rw [Nat.two_mul, ← Semiring.pow_add base initial initial]
      cases bit
      · change base ^ (initial + initial) = base ^ (initial + initial + 0)
        rw [Nat.add_zero]
      · change base ^ (initial + initial) * base = base ^ (initial + initial + 1)
        simpa only [Semiring.pow_one] using (Semiring.pow_add base (initial + initial) 1).symm
    rw [nextPower, ih]

set_option maxRecDepth 4096 in
theorem inverseExponent : exponentAfter inverseBits 0 = prime - 2 := by decide

theorem inversePower [Semiring R] (base : R) :
    powerAfter base inverseBits 1 = base ^ (prime - 2) := by
  have h := powerAfter_eq base inverseBits 0
  rw [inverseExponent, Semiring.pow_zero] at h
  exact h

/-- info: 'NetCrypto.Field25519Power.inversePower' depends on axioms: [propext] -/
#guard_msgs in
#print axioms inversePower

end NetCrypto.Field25519Power
