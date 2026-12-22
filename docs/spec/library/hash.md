## 17.20 Hash

<!-- R-17-HASH-1, normal -->
Cryptographic and general-purpose hash functions. Used for data
integrity, checksums, API authentication, and content addressing.
All hash functions are pure — they compute a deterministic digest
from input bytes.

```brava
package Hash is

    use Collections

public

    # A computed hash digest as a fixed-length byte sequence.
    group Digest is Equatable, Formattable
        bytes: List(Byte)
    end Digest

    # SHA-256: 32-byte digest. The standard choice for data
    # integrity and content addressing.
    function sha_256(data: List(Byte)) return Digest
        require none
        ensure  none

    # SHA-512: 64-byte digest. Higher security margin.
    function sha_512(data: List(Byte)) return Digest
        require none
        ensure  none

    # SHA-256 of a string's UTF-8 encoding. Convenience.
    function sha_256(s: String) return Digest
        require none
        ensure  none

    # SHA-512 of a string's UTF-8 encoding. Convenience.
    function sha_512(s: String) return Digest
        require none
        ensure  none

    # SHA-1: 20-byte digest (FIPS 180-4). Broken for collision
    # resistance; only for protocols that fix it (R-17-HASH-SHA1-1).
    function sha_1(data: List(Byte)) return Digest
        require none
        ensure  none

    # HMAC: keyed hash for message authentication.
    # Uses SHA-256 as the underlying hash function.
    function hmac_256(key: List(Byte),
                      data: List(Byte)) return Digest
        require none
        ensure  none

    # Return the hex string representation of a digest.
    # e"e3b0c44298fc1c149afbf4c8996fb92427ae41e4..."
    function to_hex(d: Digest) return String
        require none
        ensure  none

    # Compare two digests in constant time.
    # Prevents timing attacks when verifying authentication tokens.
    function constant_time_equal(a: Digest, b: Digest) return Boolean
        require none
        ensure  none

end Hash
```

<!-- R-17-HASH-2, normal -->
- All hash functions are pure. No gateway required — the
  implementation is a pure algorithm on bytes.
<!-- R-17-HASH-3, normal -->
- `Digest.bytes` gives the raw bytes for use in binary protocols.
  `to_hex` gives the conventional hex string for display and text
  protocols.
<!-- R-17-HASH-4, normal -->
- `constant_time_equal` prevents timing side-channel attacks. Use
  it when comparing digests for authentication. Derived equality on
  `Digest` compares its byte List with the same timing (R-17-LIST-5).
<!-- R-17-HASH-5, normal -->
- **Timing statement (R-00-INPUT-7).** The time of `sha_256`, `sha_512`
  and `hmac_256` depends on the lengths of their inputs and on nothing
  else: no branch and no index depends on the value of a message or key
  byte, and a key longer than the 64-byte block is hashed first, so the
  length of a key is not secret. `constant_time_equal` reads every byte
  of two digests of equal length whatever the first difference; the
  lengths decide early and are public. `to_hex` computes each digit arithmetically and
  uses the byte positions and length for traversal. The statement is about the Brava source; the machine
  code the backend emits is not verified for it. The cost is linear: a
  digest of `n` bytes takes `O(n)` time and space, and no input of any
  length or content panics. The `Crypto` primitives state the same rule
  in R-17-CRYPTO-1; the assurance of their implementations is tracked in
  the crypto qualification record (End-to-end assurance).
<!-- R-17-HASH-SHA1-1, normal -->
- `sha_1(data)` is the SHA-1 digest of FIPS 180-4: 20 bytes, pure, for
  every input of any length. SHA-1 is broken for collision resistance:
  two different inputs with the same digest can be computed. It exists
  for protocols that fix it, such as the WebSocket handshake
  (RFC 6455 §1.3), where the digest proves only that the peer speaks
  the protocol; no Brava library uses it for security, and a program
  that needs integrity or authentication uses `sha_256`, `sha_512` or
  `hmac_256`. The package's description in `standard_source` carries
  the same warning. Its time depends on the length of the input only,
  as R-17-HASH-5 states for the other digests.
