import NetCrypto.P256Domain

/-!
Acceptance and results of `p256_agree`, `p256_public` and
`verify_ecdsa_sha256` in `standard_source/NetP256/net_p256.brava`.

The models follow the order of the source checks. Their arithmetic is
stated through the representation theorems of `P256Domain` and the
point theorems of `P256Points` and `P256Scalar`: a residue comparison
decides congruence of the represented values (`mrep_eq_iff`),
`from_bytes` accepts exactly the encodings below the modulus, and the
scalar and point operations are the affine ones.

* `validScalar_iff`: a secret is accepted exactly when it has 32 octets
  and its value lies in `1 .. n - 1`.
* `publicKey_iff`: a peer point is accepted exactly when it is an
  uncompressed SEC 1 encoding of 65 octets whose coordinates are below
  `p` and satisfy `y^2 = x^3 - 3x + b`.
* `verify_iff`: the signature check accepts exactly when FIPS 186-5
  §6.4.2 accepts, given the group operations.
-/
namespace NetCrypto.P256Protocol

open NetCrypto.P256Words
open NetCrypto.P256Domain
open NetCrypto.P256Scalar

local notation "radix" => (4294967296 : Nat)

/-! ### Comparing residues -/

theorem val_inj : ∀ (as bs : List Nat), as.length = bs.length → Limbs as → Limbs bs →
    val as = val bs → as = bs
  | [], [], _, _, _, _ => rfl
  | a :: as, b :: bs, h, la, lb, e => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    rw [limbs_cons] at la lb
    simp only [val] at e
    have lo : a = b := by
      have := congrArg (· % radix) e
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt la.1, Nat.mod_eq_of_lt lb.1] at this
      exact this
    subst lo
    have hi : val as = val bs := by omega
    rw [val_inj as bs h la.2 lb.2 hi]
  | [], _ :: _, h, _, _, _ => by simp at h
  | _ :: _, [], h, _, _, _ => by simp at h

/-- Two canonical residues are equal exactly when the values they
represent are congruent. `zero_mask` and the `==` and `<>` tests of the
source compare residues. -/
theorem mrep_eq_iff (ring : Ring) {r s : List Nat} {x y : Nat}
    (hr : MRep ring.modulus r x) (hs : MRep ring.modulus s y) :
    r = s ↔ x % val ring.modulus = y % val ring.modulus := by
  obtain ⟨lr, limr, ltr, cr⟩ := hr
  obtain ⟨ls, lims, lts, cs⟩ := hs
  constructor
  · intro e
    subst e
    apply mod_eq_of_congruent
    apply congruent_cancel ring.rInverse
    exact congruent_trans (congruent_symm cr) cs
  · intro e
    apply val_inj r s (by rw [lr, ls]) limr lims
    have c : Congruent (val ring.modulus) (val r) (val s) := by
      apply congruent_trans cr
      apply congruent_trans _ (congruent_symm cs)
      exact congruent_mul (congruent_of_mod_eq e) (congruent_refl _ _)
    have m := mod_eq_of_congruent c
    rwa [Nat.mod_eq_of_lt ltr, Nat.mod_eq_of_lt lts] at m

/-! ### Accepted encodings -/

/-- `from_bytes`: at most `4 * width` octets whose value is below the
modulus; `subtract_words` reports the borrow that decides it. -/
def fromBytesAccepts (modulus : Nat) (bytes : List Nat) : Bool :=
  bytes.length ≤ 32 && bytesValue bytes < modulus

/-- `valid_scalar`: 32 octets, accepted by `from_bytes` on the order,
and a nonzero residue by `zero_mask`. -/
def validScalar (bytes : List Nat) : Bool :=
  bytes.length == 32 && fromBytesAccepts n bytes && bytesValue bytes % n != 0

theorem validScalar_iff (bytes : List Nat) :
    validScalar bytes = true ↔ bytes.length = 32 ∧ 1 ≤ bytesValue bytes ∧ bytesValue bytes < n := by
  simp only [validScalar, fromBytesAccepts, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨⟨l, _, lt⟩, nz⟩
    refine ⟨l, ?_, lt⟩
    rcases Nat.eq_zero_or_pos (bytesValue bytes) with z | p
    · rw [z] at nz; simp at nz
    · exact p
  · rintro ⟨l, one, lt⟩
    refine ⟨⟨l, by omega, lt⟩, ?_⟩
    rw [Nat.mod_eq_of_lt lt]; omega

/-- The curve coefficient `b` of SEC 2. -/
def curveB : Nat := 0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b

/-- `public_key_point`: 65 octets with the uncompressed prefix, both
coordinates accepted by `from_bytes` on the field, and the residue test
`square(y) <> x^3 - 3x + b`. The residue test is stated as congruence
modulo `p` by `mrep_eq_iff`. -/
def publicKey (peer : List Nat) : Bool :=
  peer.length == 65 && peer.headD 0 == 4 &&
  fromBytesAccepts p ((peer.drop 1).take 32) && fromBytesAccepts p (peer.drop 33) &&
  (let x := bytesValue ((peer.drop 1).take 32)
   let y := bytesValue (peer.drop 33)
   (y * y) % p == (x * x * x + (p - 3) * x + curveB) % p)

theorem publicKey_iff (peer : List Nat) :
    publicKey peer = true ↔
      peer.length = 65 ∧ peer.headD 0 = 4 ∧
      bytesValue ((peer.drop 1).take 32) < p ∧ bytesValue (peer.drop 33) < p ∧
      (bytesValue (peer.drop 33) ^ 2) % p =
        (bytesValue ((peer.drop 1).take 32) ^ 3 + (p - 3) * bytesValue ((peer.drop 1).take 32) + curveB) % p := by
  simp only [publicKey, fromBytesAccepts, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨l, h⟩, _, xl⟩, _, yl⟩, eq⟩
    refine ⟨l, h, xl, yl, ?_⟩
    rw [Nat.pow_two, show ∀ a : Nat, a ^ 3 = a * a * a from fun a => by grind]; exact eq
  · rintro ⟨l, h, xl, yl, eq⟩
    refine ⟨⟨⟨⟨l, h⟩, ?_, xl⟩, ?_, yl⟩, ?_⟩
    · simp [l]
    · simp [l]
    · rw [Nat.pow_two, show ∀ a : Nat, a ^ 3 = a * a * a from fun a => by grind] at eq; exact eq

/-! ### ECDSA verification -/

section Verify

variable {Pt : Type}

/-- The group operations the verifier uses: scalar multiples, their sum,
the point at infinity and the affine x-coordinate. -/
structure Group (Pt : Type) where
  smul : Nat → Pt → Pt
  add : Pt → Pt → Pt
  infinity : Pt
  xCoordinate : Pt → Nat

/-- FIPS 186-5 §6.4.2, steps 2-8, for the reduced digest `e`. `w` is the
inverse of `s` modulo `n`. -/
def verifySpec [DecidableEq Pt] (g : Group Pt) (base signer : Pt) (e r s w : Nat) : Bool :=
  if 1 ≤ r ∧ r < n ∧ 1 ≤ s ∧ s < n then
    let point := g.add (g.smul (e * w % n) base) (g.smul (r * w % n) signer)
    decide (point ≠ g.infinity) && g.xCoordinate point % n == r
  else false

/-- `verify_ecdsa_sha256` after the DER parse. `from_bytes` on the order
rejects `r` or `s` at or above `n`, `zero_mask` rejects zero, the digest
is reduced once (`from_bytes_reduced`), `residue_power` with `n - 2`
gives the inverse, `to_bytes` gives `u1` and `u2` below `n`,
`affine` rejects the point at infinity, and the x-coordinate is reduced
once and compared with `r` as residues. -/
def verifyImpl [DecidableEq Pt] (g : Group Pt) (base signer : Pt) (digest r s inverse : Nat) : Bool :=
  if r < n ∧ s < n then
    if r % n = 0 ∨ s % n = 0 then false
    else
      let e := digest % n
      let point := g.add (g.smul (e * inverse % n) base) (g.smul (r * inverse % n) signer)
      if point = g.infinity then false
      else g.xCoordinate point % n == r % n
  else false

theorem verify_iff [DecidableEq Pt] (g : Group Pt) (base signer : Pt) (digest r s w : Nat) :
    verifyImpl g base signer digest r s w = verifySpec g base signer (digest % n) r s w := by
  have np : 0 < n := by decide
  unfold verifyImpl verifySpec
  by_cases range : r < n ∧ s < n
  · obtain ⟨rl, sl⟩ := range
    by_cases zero : r % n = 0 ∨ s % n = 0
    · have : ¬(1 ≤ r ∧ r < n ∧ 1 ≤ s ∧ s < n) := by
        rw [Nat.mod_eq_of_lt rl, Nat.mod_eq_of_lt sl] at zero; omega
      rw [if_pos ⟨rl, sl⟩, if_pos zero, if_neg this]
    · have spec : 1 ≤ r ∧ r < n ∧ 1 ≤ s ∧ s < n := by
        rw [Nat.mod_eq_of_lt rl, Nat.mod_eq_of_lt sl] at zero; omega
      simp only [rl, sl, and_self, ite_true, zero, ite_false, spec, Nat.mod_eq_of_lt rl]
      split <;> simp_all
  · have : ¬(1 ≤ r ∧ r < n ∧ 1 ≤ s ∧ s < n) := by omega
    simp [range, this]

/-- The digest of SHA-256 is below `2n`, so the single reduction of
`from_bytes_reduced` gives `e mod n`, and the x-coordinate is below
`p < 2n`, so its single reduction gives `x mod n`. -/
theorem one_reduction_suffices : 2 ^ 256 < 2 * n ∧ p < 2 * n := by decide

end Verify

/-! ### Key agreement -/

section Agree

variable {Pt : Type}

/-- `p256_agree`: the scalar and peer checks, then the x-coordinate of
`d * Q`, or no result at infinity. -/
def agreeImpl [DecidableEq Pt] (g : Group Pt) (secret peer : List Nat) (point : Pt) : Option Nat :=
  if validScalar secret ∧ publicKey peer then
    let shared := g.smul (bytesValue secret) point
    if shared = g.infinity then none else some (g.xCoordinate shared)
  else none

/-- A shared secret is produced only for an accepted scalar and an
accepted peer point, and it is the x-coordinate of `d * Q`. -/
theorem agree_spec [DecidableEq Pt] (g : Group Pt) (secret peer : List Nat) (point : Pt) (x : Nat)
    (h : agreeImpl g secret peer point = some x) :
    secret.length = 32 ∧ 1 ≤ bytesValue secret ∧ bytesValue secret < n ∧ publicKey peer = true ∧
      g.smul (bytesValue secret) point ≠ g.infinity ∧
      x = g.xCoordinate (g.smul (bytesValue secret) point) := by
  unfold agreeImpl at h
  split at h
  · rename_i ok
    obtain ⟨vs, pk⟩ := ok
    obtain ⟨l, one, lt⟩ := (validScalar_iff secret).mp vs
    dsimp only at h
    split at h
    · simp at h
    · rename_i ne
      simp only [Option.some.injEq] at h
      exact ⟨l, one, lt, pk, ne, h.symm⟩
  · simp at h

end Agree

end NetCrypto.P256Protocol
