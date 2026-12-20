import NetCrypto.RsaProof
import NetCrypto.RsaVectors

/-!
The RSA known answers of `RsaVectors` on the implementation model (finding
#2233, item 4b). `RsaVectors` checks six answers on the RFC 8017
specification (`RsaSpec`) by kernel evaluation. Here the same key, given to
`rsa_public_key` as the octets `unsigned_integer` returns (minimal, base
256), is accepted by the model of the Brava code (`RsaImpl.rsaKey`), and the
models of `verify_pkcs1_sha256` and `verify_pss_sha256` (`RsaImpl.verifyPkcs1`,
`RsaImpl.verifyPss`) give the six answers: the implementation equals the
specification on these inputs by `RsaProof.verifyPkcs1_eq` and
`RsaProof.verifyPss_eq`, whose hypotheses (the key facts and the octet
bounds) are checked here by the kernel. The DER step before
(`DerProof.rsaPublicKey_spec`, `derPair_iff`) is proved for every input.
-/
namespace NetCrypto.RsaImplVectors
open NetCrypto.RsaImpl NetCrypto.RsaProof NetCrypto.RsaVectors NetCrypto.P256Scalar

/-- The modulus and exponent octets `unsigned_integer` returns for the vector key. -/
def modulusOctets : List Nat := RsaSpec.digits key.n 256
def exponentOctets : List Nat := RsaSpec.digits key.e 3

theorem modulus_value : bytesValue modulusOctets = key.n := by decide +kernel
theorem exponent_value : bytesValue exponentOctets = key.e := by decide +kernel
theorem modulus_octets : ∀ o ∈ modulusOctets, o < 256 := by decide +kernel
theorem exponent_octets : ∀ o ∈ exponentOctets, o < 256 := by decide +kernel
theorem modulus_minimal : modulusOctets.length ≤ 1 ∨ modulusOctets.headD 0 ≠ 0 := by decide +kernel
theorem exponent_minimal : exponentOctets.length ≤ 1 ∨ exponentOctets.headD 0 ≠ 0 := by decide +kernel
theorem message_octets : ∀ o ∈ message, o < 256 := by decide +kernel
theorem other_octets : ∀ o ∈ other, o < 256 := by decide +kernel
theorem pkcs1_octets : ∀ o ∈ pkcs1, o < 256 := by decide +kernel
theorem pss_octets : ∀ o ∈ pss, o < 256 := by decide +kernel

theorem key_eq : (⟨bytesValue modulusOctets, bytesValue exponentOctets⟩ : RsaSpec.PublicKey) = key := by
  rw [modulus_value, exponent_value]

/-- `rsa_public_key` (after its DER reads) accepts the vector key. -/
theorem rsaKey_vector : ∃ k, rsaKey modulusOctets exponentOctets = some k ∧ KeyFacts modulusOctets exponentOctets k := by
  have facts := rsaKey_facts modulusOctets exponentOctets modulus_octets exponent_octets modulus_minimal
    exponent_minimal
  have hp : RsaSpec.ProfileKey ⟨bytesValue modulusOctets, bytesValue exponentOctets⟩ := by
    rw [key_eq]; unfold RsaSpec.ProfileKey; exact of_decide_eq_true key_profile
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (facts.1.2 hp)
  exact ⟨k, hk, facts.2 k hk⟩

/-- **`implementation_vectors`**: the six known answers on the implementation model. -/
theorem implementation_vectors : ∃ k, rsaKey modulusOctets exponentOctets = some k ∧
    verifyPkcs1 k message pkcs1 = true ∧ verifyPkcs1 k other pkcs1 = false ∧
    verifyPss k message pss = true ∧ verifyPss k other pss = false ∧ verifyPss k message pkcs1 = false := by
  obtain ⟨k, hk, kf⟩ := rsaKey_vector
  refine ⟨k, hk, ?_, ?_, ?_, ?_, ?_⟩
  · rw [verifyPkcs1_eq _ _ k kf exponent_octets _ _ message_octets pkcs1_octets, key_eq]; exact pkcs1_accepts
  · rw [verifyPkcs1_eq _ _ k kf exponent_octets _ _ other_octets pkcs1_octets, key_eq]; exact pkcs1_rejects_other
  · rw [verifyPss_eq _ _ k kf exponent_octets _ _ message_octets pss_octets, key_eq]; exact pss_accepts
  · rw [verifyPss_eq _ _ k kf exponent_octets _ _ other_octets pss_octets, key_eq]; exact pss_rejects_other
  · rw [verifyPss_eq _ _ k kf exponent_octets _ _ message_octets pkcs1_octets, key_eq]; exact pss_rejects_pkcs1

#print axioms implementation_vectors

end NetCrypto.RsaImplVectors
