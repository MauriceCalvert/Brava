import NetCrypto.DerProof

/-!
The length-octet limit of the DER reader (finding #2233, item 4a).
`read_length` rejects a long-form length with more than
`LONG_LENGTH_MAX_OCTETS` = 4 octets (`readLength_width`; the statement and
the constant are pinned by `tools/check_der.py`, mutants DR4, DR19, DR28).
X.690 itself allows any number. The limit rejects no DER that a Brava list
can hold: a minimal (DER) length needs more than 4 octets exactly when it is
at least 2^32 (`natOctets_length_le`), and an element with such a length is
longer than `MAX_LENGTH` = 2^32 octets, the most a Brava list holds
(`tlv_long`). So the `length ≤ MAX_LENGTH` hypothesis of
`DerProof.derPair_iff` is the Brava list bound, not an extra restriction of
the reader.
-/
namespace NetCrypto.DerWidth
open NetCrypto.DerSpec NetCrypto.DerImpl

/-- `read_length` returns no length whose long form has more than 4 octets. -/
theorem readLength_width (bytes : List Nat) (start limit initial : Nat) (hget : getAt bytes start = some initial)
    (hlong : SHORT_LENGTH_LIMIT ≤ initial) (hwide : LONG_LENGTH_MAX_OCTETS < initial &&& LOW_SEVEN_MASK) :
    readLength bytes start limit = none := by
  unfold readLength
  split
  · rfl
  · rw [hget]
    simp [Nat.not_lt.mpr hlong, hwide]

/-- The minimal base-256 form of `n` has at most `k` octets exactly when `n < 256^k`. -/
theorem natOctets_length_le : ∀ (k n : Nat), (natOctets n).length ≤ k ↔ n < 256 ^ k := by
  intro k
  induction k with
  | zero =>
    intro n
    by_cases h : n = 0
    · subst h; simp [natOctets_zero]
    · rw [natOctets_pos n (by omega)]; simp; omega
  | succ k ih =>
    intro n
    by_cases h : n = 0
    · subst h; simp [natOctets_zero]; exact Nat.pow_pos (by decide)
    · rw [natOctets_pos n (by omega), List.length_append, List.length_singleton, Nat.add_le_add_iff_right, ih,
        Nat.pow_succ]
      exact Nat.div_lt_iff_lt_mul (by decide)

/-- A DER element whose length needs more than 4 length octets is longer
than any Brava list. -/
theorem tlv_long (identifier : Nat) (contents : List Nat) (h : 4 < (natOctets contents.length).length) :
    MAX_LENGTH < (tlv identifier contents).length := by
  have hl : 256 ^ 4 ≤ contents.length := by
    apply Nat.le_of_not_lt; intro hc
    have := (natOctets_length_le 4 contents.length).mpr hc; omega
  unfold tlv MAX_LENGTH
  simp only [List.length_cons, List.length_append]
  have : (256 : Nat) ^ 4 = 2 ^ 32 := by decide
  omega

/-- Every DER length a Brava list can carry has at most 4 length octets. -/
theorem derLength_fits (identifier : Nat) (contents : List Nat)
    (fits : (tlv identifier contents).length ≤ MAX_LENGTH) : (derLength contents.length).length ≤ 1 + 4 := by
  have h : (natOctets contents.length).length ≤ 4 := by
    by_cases hc : 4 < (natOctets contents.length).length
    · exact absurd fits (Nat.not_le.mpr (tlv_long identifier contents hc))
    · omega
  unfold derLength
  split <;> simp <;> omega

#print axioms readLength_width
#print axioms natOctets_length_le
#print axioms tlv_long
#print axioms derLength_fits

end NetCrypto.DerWidth
