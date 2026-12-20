import NetCrypto.MontgomeryImpl

/-!
The two rings `NetP256` builds, `montgomery(PRIME)` and `montgomery(ORDER)`,
through the width-generic setup of finding #2220 (`MontgomeryImpl`).

`field_setup` and `order_setup`: each call returns a ring whose limbs,
factor, `one` and `squared_radix` are those of `P256Domain` (`modulusP`,
`factorP`, and representatives of 1 and `R = 2^256`). This discharges the
`hone` hypothesis of `P256Domain.powerWords_rep`, `P256Field.inverseP_rep`
and `P256Field.inverseN_rep` for the rings the source builds at run time.
-/
namespace NetCrypto.P256Setup

open NetCrypto.P256Words NetCrypto.P256Domain NetCrypto.P256Scalar
open NetCrypto.MontgomeryRing NetCrypto.MontgomeryBytes NetCrypto.MontgomeryImpl

theorem rep_mrep (g : WRing) (w : g.width = 8) (r : List Nat) (x : Nat) (h : Rep g r x) :
    MRep g.modulus r x := by
  obtain ⟨l, lim, lt, c⟩ := h
  refine ⟨by rw [l, w], lim, lt, ?_⟩
  have : MontgomeryRing.bigR g = P256Domain.bigR := by
    simp only [MontgomeryRing.bigR, P256Domain.bigR, w]
  rw [← this]; exact c

/-- What `montgomery(bytes)` gives for a P-256 constant: the ring of
`P256Domain` on the limbs `decodeWords bytes 8`. -/
theorem setup (bytes : List Nat) (octets : ∀ b ∈ bytes, b < 256) (len : bytes.length = 32)
    (head : bytes.headD 0 ≠ 0) (odd : bytesValue bytes % 2 = 1) (gt1 : 1 < bytesValue bytes) :
    ∃ r, montgomery bytes = some r ∧ r.modulus = decodeWords bytes 8 ∧
      r.factor = negativeInverse ((decodeWords bytes 8).headD 0) ∧
      MRep r.modulus r.one 1 ∧ MRep r.modulus r.rr P256Domain.bigR := by
  have some := (montgomery_some bytes octets).mpr ⟨by omega, by omega, head, odd, gt1⟩
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp some
  obtain ⟨⟨⟨g, gm, gw, gf, gone, grr⟩, _, _, _⟩, hw⟩ := montgomery_good bytes octets r hr
  have fields : r.modulus = decodeWords bytes 8 ∧ r.factor = negativeInverse ((decodeWords bytes 8).headD 0) := by
    have hr' := hr
    unfold montgomery at hr'
    rw [if_neg (by omega), len] at hr'
    dsimp only at hr'
    rw [show (32 + 4 - 1) / 4 = 8 from rfl] at hr'
    split at hr'
    · cases hr'
    · cases hr'; exact ⟨rfl, rfl⟩
  have g8 : g.width = 8 := by rw [gw, hw, len]
  refine ⟨r, hr, fields.1, fields.2, ?_, ?_⟩
  · rw [← gm]; exact rep_mrep g g8 _ _ gone
  · rw [← gm]
    have := rep_mrep g g8 _ _ grr
    simpa [MontgomeryRing.bigR, P256Domain.bigR, g8] using this

theorem field_setup : ∃ r, montgomery PRIME = some r ∧ r.modulus = modulusP ∧ r.factor = factorP ∧
    MRep modulusP r.one 1 ∧ MRep modulusP r.rr P256Domain.bigR := by
  obtain ⟨r, h, m, f, o, rr⟩ := setup PRIME (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel)
  have m' : r.modulus = modulusP := m
  exact ⟨r, h, m', f, by rw [← m']; exact o, by rw [← m']; exact rr⟩

theorem order_setup : ∃ r, montgomery ORDER = some r ∧ r.modulus = modulusN ∧ r.factor = factorN ∧
    MRep modulusN r.one 1 ∧ MRep modulusN r.rr P256Domain.bigR := by
  obtain ⟨r, h, m, f, o, rr⟩ := setup ORDER (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel)
  have m' : r.modulus = modulusN := m
  exact ⟨r, h, m', f, by rw [← m']; exact o, by rw [← m']; exact rr⟩

end NetCrypto.P256Setup
