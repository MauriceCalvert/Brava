import Lean

namespace NetCrypto.MachineBounds

/-- The Ed25519 scalar accumulator adds two residues and at most one
extra bit. One subtraction suffices to return the canonical residue. -/
theorem scalarAddReduce (modulus left right bit : Nat)
    (leftBound : left < modulus) (rightBound : right < modulus)
    (bitBound : bit ≤ 1) :
    let added := left + right + bit
    (if added < modulus then added else added - modulus) = added % modulus := by
  dsimp
  by_cases smaller : left + right + bit < modulus
  · rw [ite_eq_left smaller, Nat.mod_eq_of_lt smaller]
  · rw [ite_eq_right smaller]
    have leMod : modulus ≤ left + right + bit := by omega
    have remainderBound : left + right + bit - modulus < modulus := by omega
    rw [Nat.mod_eq_sub_mod leMod, Nat.mod_eq_of_lt remainderBound]

/-- The scalar byte addition keeps the full sum, including its carry. -/
theorem scalarByteAdd (left right carry : Nat) (leftByte : left < 256)
    (rightByte : right < 256) (carryBit : carry ≤ 1) :
    (left + right + carry) % 512 = left + right + carry := by
  exact Nat.mod_eq_of_lt (by omega)

/-- Adding the complement and inverse borrow gives the biased byte difference. -/
theorem scalarByteSubtract (left right borrow : Nat) (leftByte : left < 256)
    (rightByte : right < 256) (borrowBit : borrow ≤ 1) :
    (left + (255 - right) + (1 - borrow)) % 512 = 256 + left - right - borrow := by
  have bounded : left + (255 - right) + (1 - borrow) < 512 := by omega
  rw [Nat.mod_eq_of_lt bounded]
  omega

/-- Recombining the low half and the carry-adjusted high half gives
the low 64 bits of SHA-512 word addition. Each operand is given by
its 32-bit halves. -/
theorem sha512SplitAdd (lowA lowB highA highB : Nat) :
    let base := 2 ^ 32
    let low := lowA + lowB
    let high := highA + highB + low / base
    low % base + base * (high % base) =
      (lowA + base * highA + (lowB + base * highB)) % (base * base) := by
  dsimp
  have lowParts := Nat.mod_add_div (lowA + lowB) (2 ^ 32)
  have highParts := Nat.mod_add_div (highA + highB + (lowA + lowB) / (2 ^ 32)) (2 ^ 32)
  omega

end NetCrypto.MachineBounds
