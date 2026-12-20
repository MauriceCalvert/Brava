import NetCrypto.GcmImpl
import NetCrypto.AeadImpl

/-!
# TLS 1.3 record protection: both cipher branches and the record nonce

Models of `standard_source/NetTlsProtection/net_tls_protection.brava`
(`CipherKey`, the key built by `new_protection`, `protect`, `authenticate`),
`NetChacha20.chacha20_key` and `NetTlsRecord.record_nonce`. The statements
of these functions are pinned exactly by `tools/check_tls_protection.py`,
which also generates `TlsProtectionSource.lean` (the constants and the
`rfl` links).

* `Chacha20Key` holds its octets unchanged (`material = bytes`), and
  `keystream_block` reads `key.material`; so a ChaCha key is modelled as its
  material, which is what `ChachaImpl`/`AeadImpl` take.
* ChaCha20-Poly1305 branch: `protect_chacha` (RFC 8439 §2.8 seal, or `NONE`
  above `MAX_LENGTH`), `authenticate_chacha` (§2.8 open),
  `authenticate_chacha_wrong_tag`, `authenticate_protect_chacha` (round trip),
  `newKey_chacha`.
* AES-128-GCM branch: `protect_aes128`, `authenticate_aes128`,
  `authenticate_protect_aes128`.
* `recordNonce_eq`: `record_nonce` is the RFC 8446 §5.3 per-record nonce
  (the 64-bit sequence number, big-endian, left-padded to the IV length and
  XORed with the IV); `recordNonce_none` for an IV that is not 12 octets.
-/

namespace NetCrypto.TlsProtectionImpl
open NetCrypto.AeadSpec

/-- `RecordCipher` (NetTlsKeys). -/
inductive RecordCipher | aes128Gcm | chacha20Poly1305
  deriving DecidableEq

/-- `CipherKey`: `AesCipher(aes: AesKey)` holds the AES round keys,
`ChachaKey(chacha: Chacha20Key)` the ChaCha20 key material. -/
inductive CipherKey | aes (keys : List (List Nat)) | chacha (material : List Nat)
  deriving DecidableEq

/-- `chacha20_key` (`CHACHA20_KEY_BYTES = 32`); the constructor stores the octets. -/
def chacha20Key (bytes : List Nat) : Option (List Nat) :=
  if bytes.length ≠ 32 then none else some bytes

/-- The key `new_protection` stores for `cipher`, from `material.key`
(`NONE` makes `new_protection` return `NONE`). -/
def newKey (material : List Nat) : RecordCipher → Option CipherKey
  | .aes128Gcm =>
    match AesImpl.aes128Key material with
    | some key => some (.aes key)
    | none => none
  | .chacha20Poly1305 =>
    match chacha20Key material with
    | some key => some (.chacha key)
    | none => none

/-- `protect`. -/
def protect : CipherKey → List Nat → List Nat → List Nat → Option (List Nat)
  | .aes keys, nonce, inner, header => GcmImpl.gcmSeal keys nonce inner header
  | .chacha key, nonce, inner, header => AeadImpl.sealRecord key nonce inner header

/-- `authenticate`. -/
def authenticate : CipherKey → List Nat → List Nat → List Nat → Option (List Nat)
  | .aes keys, nonce, sealed, header => GcmImpl.openRecord keys nonce sealed header
  | .chacha key, nonce, sealed, header => AeadImpl.openRecord key nonce sealed header

/-! ### ChaCha20-Poly1305 -/

theorem newKey_chacha (material : List Nat) :
    newKey material .chacha20Poly1305 = if material.length = 32 then some (.chacha material) else none := by
  unfold newKey chacha20Key
  by_cases h : material.length = 32 <;> simp [h]

open AeadImpl in
/-- **ChaCha20-Poly1305 `protect` is RFC 8439 §2.8 AEAD encryption** (ciphertext
then tag) under the key `new_protection` builds, whenever the authenticated
data fit `MAX_LENGTH`; otherwise `NONE`. -/
theorem protect_chacha (material nonce inner header : List Nat) (hk : Octets material)
    (lk : material.length = 32) (hn : Octets nonce) (ln : nonce.length = 12) (hp : Octets inner)
    (ha : Octets header) (bp : inner.length ≤ maxLength) :
    newKey material .chacha20Poly1305 = some (.chacha material) ∧
      protect (.chacha material) nonce inner header =
        if Fits header inner then some (aeadSeal material nonce inner header) else none := by
  refine ⟨by simp [newKey_chacha, lk], ?_⟩
  exact sealRecord_eq material nonce inner header hk hn lk ln hp ha bp

open AeadImpl in
/-- **ChaCha20-Poly1305 `authenticate` is RFC 8439 §2.8 decryption with the tag
check**, `NONE` above `MAX_LENGTH`. -/
theorem authenticate_chacha (material nonce sealed header : List Nat) (hk : Octets material)
    (lk : material.length = 32) (hn : Octets nonce) (ln : nonce.length = 12) (hs : Octets sealed)
    (ha : Octets header) (bs : sealed.length ≤ maxLength) :
    authenticate (.chacha material) nonce sealed header =
      if Fits header (sealed.take (sealed.length - 16)) then aeadOpen material nonce sealed header else none :=
  openRecord_eq material nonce sealed header hk hn lk ln hs ha bs

open AeadImpl in
/-- **A wrong tag gives `NONE`**: no plaintext is released unless the received
tag is the RFC 8439 tag of the ciphertext. -/
theorem authenticate_chacha_wrong_tag (material nonce sealed header : List Nat) (hk : Octets material)
    (lk : material.length = 32) (hn : Octets nonce) (ln : nonce.length = 12) (hs : Octets sealed)
    (ha : Octets header) (bs : sealed.length ≤ maxLength)
    (wrong : tag material nonce (sealed.take (sealed.length - 16)) header ≠ sealed.drop (sealed.length - 16)) :
    authenticate (.chacha material) nonce sealed header = none :=
  openRecord_wrong_tag material nonce sealed header hk hn lk ln hs ha bs wrong

open AeadImpl in
/-- Round trip: `authenticate` of what `protect` produced is the inner record. -/
theorem authenticate_protect_chacha (material nonce inner header sealed : List Nat) (hk : Octets material)
    (lk : material.length = 32) (hn : Octets nonce) (ln : nonce.length = 12) (hp : Octets inner)
    (ha : Octets header) (bp : inner.length ≤ maxLength - 16)
    (h : protect (.chacha material) nonce inner header = some sealed) :
    authenticate (.chacha material) nonce sealed header = some inner :=
  openRecord_sealRecord material nonce inner header sealed hk hn lk ln hp ha bp h

/-! ### AES-128-GCM -/

open AesImpl GcmImpl in
/-- AES-128-GCM `protect` under the key `new_protection` builds is GCM-AE
(SP 800-38D) with FIPS 197 AES-128. -/
theorem protect_aes128 (K nonce inner header : List Nat) (hK : Block K) (ho : Octets nonce) (hp : Octets inner)
    (ha : Octets header) (hal : header.length ≤ GcmImpl.maxLength) :
    ∃ keys, newKey K .aes128Gcm = some (.aes keys) ∧
      protect (.aes keys) nonce inner header =
        if nonce.length = 12 ∧ inner.length ≤ GcmImpl.maxLength - 16 then
          some ((GcmSpec.encrypt (AesSpec.aes128 K) nonce inner header).1 ++
            (GcmSpec.encrypt (AesSpec.aes128 K) nonce inner header).2)
        else none := by
  obtain ⟨keys, h1, h2⟩ := seal_aes128 K nonce inner header hK ho hp ha hal
  exact ⟨keys, by simp only [newKey, h1], h2⟩

open AesImpl GcmImpl in
/-- AES-128-GCM `authenticate` is GCM-AD with FIPS 197 AES-128. -/
theorem authenticate_aes128 (K nonce sealed header : List Nat) (hK : Block K) (ho : Octets nonce)
    (hs : Octets sealed) (ha : Octets header) (hsl : sealed.length ≤ GcmImpl.maxLength)
    (hal : header.length ≤ GcmImpl.maxLength) :
    ∃ keys, newKey K .aes128Gcm = some (.aes keys) ∧
      authenticate (.aes keys) nonce sealed header =
        if nonce.length = 12 ∧ 16 ≤ sealed.length then
          GcmSpec.decrypt (AesSpec.aes128 K) nonce (sealed.take (sealed.length - 16)) header
            (sealed.drop (sealed.length - 16))
        else none := by
  obtain ⟨keys, h1, h2⟩ := openRecord_aes128 K nonce sealed header hK ho hs ha hsl hal
  exact ⟨keys, by simp only [newKey, h1], h2⟩

open AesImpl GcmImpl in
/-- AES-128-GCM round trip through `protect` and `authenticate`. -/
theorem authenticate_protect_aes128 (K nonce inner header : List Nat) (hK : Block K) (ho : Octets nonce) :
    ∃ keys, newKey K .aes128Gcm = some (.aes keys) ∧
      ∀ sealed, protect (.aes keys) nonce inner header = some sealed →
        authenticate (.aes keys) nonce sealed header = some inner := by
  obtain ⟨keys, h1, hk, -⟩ := aes128_keys K hK
  exact ⟨keys, by simp only [newKey, h1], fun s h => openRecord_seal keys hk nonce inner header s ho h⟩

/-! ### The record nonce (RFC 8446 §5.3) -/

/-- `get(xs, k)`: the `k`-th octet (1-based), `NONE` outside `1..count(xs)`. -/
def get1 (xs : List Nat) (k : Nat) : Option Nat := if k = 0 then none else xs[k - 1]?

/-- `record_nonce` (`NONCE_BYTES = 12`, `SEQUENCE_BYTES = 8`,
`NONCE_PREFIX_BYTES = 4`, `OCTET_MASK = 255`, `OCTET_BITS = 8`;
`ElementCount'try` succeeds within `0..MAX_LENGTH`). -/
def recordNonce (iv : List Nat) (sequence : Nat) : Option (List Nat) :=
  if iv.length ≠ 12 then none
  else
    let step := fun (st : Option (Nat × List Nat)) (i : Nat) =>
      match st with
      | none => none
      | some (remaining, suffix) =>
        if 12 - i + 1 > AeadImpl.maxLength then none
        else
          match get1 iv (12 - i + 1) with
          | none => none
          | some ivOctet =>
            let low := remaining &&& 255
            some (remaining >>> 8, (ivOctet ^^^ low) :: suffix)
    match (List.range' 1 8).foldl step (some (sequence, [])) with
    | none => none
    | some (_, suffix) => some (iv.take 4 ++ suffix)

/-- RFC 8446 §5.3: the 64-bit record sequence number in network byte order. -/
def sequenceOctets (n : Nat) : List Nat := (List.range 8).map (fun j => n / 256 ^ (7 - j) % 256)

/-- RFC 8446 §5.3: the sequence number left-padded with zeros to `iv_length`
(12) and XORed with the static IV. -/
def nonceSpec (iv : List Nat) (sequence : Nat) : List Nat :=
  List.zipWith (· ^^^ ·) (List.replicate 4 0 ++ sequenceOctets sequence) iv

private theorem low_octet (x : Nat) : x &&& 255 = x % 256 :=
  Nat.and_two_pow_sub_one_eq_mod x 8

private theorem shr8 (x : Nat) : x >>> 8 = x / 256 := by
  rw [Nat.shiftRight_eq_div_pow]

/-- **`record_nonce` is the RFC 8446 §5.3 per-record nonce** for every
12-octet IV and every sequence number (both sides read only its low 64
bits; `Word64` holds exactly those). -/
theorem recordNonce_eq (iv : List Nat) (sequence : Nat) (hl : iv.length = 12) :
    recordNonce iv sequence = some (nonceSpec iv sequence) := by
  match iv, hl with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11], _ =>
    simp [recordNonce, nonceSpec, sequenceOctets, get1, List.range', low_octet, shr8, AeadImpl.maxLength,
      Nat.div_div_eq_div_mul, List.range_succ]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact Nat.xor_comm _ _

theorem recordNonce_none (iv : List Nat) (sequence : Nat) (hl : iv.length ≠ 12) :
    recordNonce iv sequence = none := by
  simp [recordNonce, hl]

end NetCrypto.TlsProtectionImpl
