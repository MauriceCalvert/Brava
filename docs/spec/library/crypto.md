## 17.28 Crypto

<!-- R-17-CRYPTO-1, robust -->
The first release of the `Crypto` package provides constant-time,
pure-software cryptographic primitives. All primitives have
`panics none` per §16.8.
Secret values must not determine control flow, memory addresses,
variable-latency operations or panics. This applies to the emitted
implementation and the functions it calls. Public lengths and public
Ed25519 verification inputs may affect control flow. AEAD decryption
may branch on the authentication result after the constant-time tag
comparison has consumed the full tag. The `condition` argument to
`constant_time_select` is treated as secret. Implementations that
cannot meet these rules are rejected at compile time.

Operations:

- **AEAD.** `aes_256_gcm_encrypt`, `aes_256_gcm_decrypt`,
  `chacha20_poly1305_encrypt`, `chacha20_poly1305_decrypt`.
  Both encryptors append a 16-byte authentication tag to the ciphertext.
  When the plaintext is longer than `MAX_LENGTH - 16` bytes, encryption
  raises the resource panic `AllocationFailure` before allocating the
  output or processing the plaintext. Decryption returns `AuthFailure`
  for input shorter than the tag or with an invalid tag. On success,
  `AeadResult.Ok` carries the authenticated plaintext.
- **Signatures.** Ed25519: `ed25519_keypair_from_seed`,
  `ed25519_sign`, `ed25519_verify`. `ed25519_sign` is RFC 8032
  section 5.1.6 signing qualified to R-17-NET-18 (§17.12.2): the
  signature is verified with the key's public key before it is
  returned, and the empty list is returned instead when it does not
  verify or the message is longer than `MAX_LENGTH - 64` bytes.
- **Key agreement.** X25519: `x25519_keypair_from_seed`,
  `x25519_derive`.
- **KDF.** `hkdf_sha256`, `hkdf_sha512`; the output length is the
  range type `Hkdf256Length` (`0..8160`) or `Hkdf512Length`
  (`0..16320`), the RFC 5869 maximum of 255 hash lengths (R-17-CRYPTO-4).
- **Constant-time utilities.** `constant_time_select` — branch- and
  timing-independent select.

<!-- R-17-CRYPTO-2, structural -->
`HMAC` and `constant_time_equal` live in the `Hash` package
(§17.20); `Crypto` does not duplicate them.

<!-- R-17-CRYPTO-4, normal -->
**Bounded key-derivation output.** `hkdf_sha256` takes its output
length as an `Hkdf256Length` (`0..8160`, 255 times 32) and `hkdf_sha512`
as an `Hkdf512Length` (`0..16320`, 255 times 64), the maxima of RFC 5869
section 2.3. A length that comes from input is narrowed with
`Hkdf256Length'try(n)`, which is `NONE` over the bound (R-00-INPUT-1); a
value over the bound cannot reach the function, so the output
allocation is never sized by the caller beyond the RFC limit
(R-00-INPUT-3). The same holds for every primitive of this package: a
key, nonce, seed or signature length is validated or proven before the
call (the fixed lengths of the declarations).

<!-- R-17-CRYPTO-3, normal -->
**Software baseline.** Every primitive in the first release uses a
pure-software implementation on each supported target. Hardware
acceleration is deferred. A future accelerated implementation must
meet the same behavior and timing requirements. Target-feature
selection and qualification of any accelerated paths belong to that
later work.

**Key custody.** This package operates on key bytes passed by the
caller. Long-lived key custody is outside this package: it belongs to a
key-custody service, and applications that
want grant-mediated key access call such a service rather than these
primitives directly.
