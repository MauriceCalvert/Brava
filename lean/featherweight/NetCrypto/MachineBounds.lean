import NetCrypto.Field25519Carry

namespace NetCrypto.MachineBounds

/-- The propagated carry is added to a bounded schoolbook coefficient.
The implementation's 48-bit mask therefore preserves these inputs. -/
theorem fieldAccumulatorFits
    (digit : Nat) (bound : digit ≤ NetCrypto.Field25519.productLimbBound) :
    digit < 2 ^ 48 ∧ digit + NetCrypto.Field25519.carryBound < 2 ^ 48 := by
  have fits : NetCrypto.Field25519.productLimbBound +
      NetCrypto.Field25519.carryBound < 2 ^ 48 := by decide
  omega

private theorem partialProducts (terms : List (Nat × Nat))
    (bounded : ∀ term ∈ terms, term.1 < 2 ^ 29 ∧ term.2 < 2 ^ 29) :
    (terms.map (fun term => term.1 * term.2)).sum ≤ terms.length * 2 ^ 58 := by
  induction terms with
  | nil => simp
  | cons head tail ih =>
    obtain ⟨left, right⟩ := bounded head (by simp)
    have first := Nat.mul_le_mul (Nat.le_of_lt left) (Nat.le_of_lt right)
    have rest := ih (fun term member => bounded term (List.mem_cons_of_mem _ member))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have same : 2 ^ 29 * 2 ^ 29 = (2 : Nat) ^ 58 := by decide
    rw [same] at first
    omega

/-- Five products of 29-bit operands, including the preceding column's
radix-2^26 carry, fit the bound again. -/
theorem polyColumnFits (terms : List (Nat × Nat)) (count : terms.length ≤ 5)
    (bounded : ∀ term ∈ terms, term.1 < 2 ^ 29 ∧ term.2 < 2 ^ 29)
    (previous : Nat) (previousFits : previous < 2 ^ 61) :
    (terms.map (fun term => term.1 * term.2)).sum + previous / 2 ^ 26 < 2 ^ 61 := by
  have products := Nat.le_trans (partialProducts terms bounded)
    (Nat.mul_le_mul_right (2 ^ 58) count)
  omega

/-- Folding the last carry by five and carrying into the second limb
keeps that limb in 27 bits. -/
theorem polyFoldFits (first last second : Nat)
    (firstFits : first < 2 ^ 26) (lastFits : last < 2 ^ 61)
    (secondFits : second < 2 ^ 26) :
    second + (first + 5 * (last / 2 ^ 26)) / 2 ^ 26 < 2 ^ 27 := by
  omega

end NetCrypto.MachineBounds
