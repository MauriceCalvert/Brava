import NetCrypto.DerSpec
import NetCrypto.Pkcs8Impl
/-!
The PKCS#8 private keys a server identity accepts (R-17-NET-15,
docs/spec/library/net.md), as DER encodings (X.690 10, `DerSpec.tlv`):

* RFC 5208 5 `PrivateKeyInfo ::= SEQUENCE { version INTEGER (0),
  privateKeyAlgorithm AlgorithmIdentifier, privateKey OCTET STRING }`
  (no `attributes`);
* P-256 (RFC 5480 2.1.1, RFC 5915 3): the algorithm is
  `SEQUENCE { id-ecPublicKey, secp256r1 }` and the private key the DER of
  `ECPrivateKey ::= SEQUENCE { version INTEGER (1), privateKey OCTET STRING
  (32 octets), parameters [0] EXPLICIT secp256r1 OPTIONAL, publicKey [1]
  EXPLICIT BIT STRING OPTIONAL }`, the public key an uncompressed point
  (65 octets, the first 0x04; SEC 1 2.3.3) with no unused bit;
* Ed25519 (RFC 8410 7): the algorithm is `SEQUENCE { id-Ed25519 }` (no
  parameters) and the private key the DER of `CurvePrivateKey ::= OCTET
  STRING` of 32 octets.

`Accepted der m`: `der` is exactly one of these encodings, and `m` the key
material it carries. `Pkcs8Sound.readPkcs8_ok_iff` shows that
`read_pkcs8` returns `m` exactly then. The scalar range (1 .. n - 1) and the
match of a carried public key are checked by the caller
(`NetServerIdentity.identity_key`), outside this model.
-/
namespace NetCrypto.Pkcs8Spec
open NetCrypto.DerSpec NetCrypto.Pkcs8Impl

/-- The contents octets of the object identifiers (X.690 8.19): RFC 5480
2.1.1 `id-ecPublicKey` 1.2.840.10045.2.1 and `secp256r1` 1.2.840.10045.3.1.7,
RFC 8410 3 `id-Ed25519` 1.3.101.112. -/
def ID_EC_PUBLIC_KEY : List Nat := [0x2A, 0x86, 0x48, 0xCE, 0x3D, 0x02, 0x01]
def ID_SECP256R1 : List Nat := [0x2A, 0x86, 0x48, 0xCE, 0x3D, 0x03, 0x01, 0x07]
def ID_ED25519 : List Nat := [0x2B, 0x65, 0x70]

/-- `AlgorithmIdentifier { id-ecPublicKey, secp256r1 }`. -/
def ecAlgorithm : List Nat := tlv 0x30 (tlv 0x06 ID_EC_PUBLIC_KEY ++ tlv 0x06 ID_SECP256R1)

/-- `AlgorithmIdentifier { id-Ed25519 }`. -/
def edAlgorithm : List Nat := tlv 0x30 (tlv 0x06 ID_ED25519)

/-- The `[0]` parameters of an `ECPrivateKey`, when present. -/
def ecParameters (params : Bool) : List Nat := if params then tlv 0xA0 (tlv 0x06 ID_SECP256R1) else []

/-- The `[1]` public key of an `ECPrivateKey`, when present. -/
def ecPublic : Option (List Nat) → List Nat
  | none => []
  | some point => tlv 0xA1 (tlv 0x03 (0 :: point))

/-- The DER of `ECPrivateKey` (RFC 5915 3). -/
def ecPrivateKey (secret : List Nat) (params : Bool) (point : Option (List Nat)) : List Nat :=
  tlv 0x30 (tlv 0x02 [1] ++ tlv 0x04 secret ++ ecParameters params ++ ecPublic point)

/-- The DER of a P-256 `PrivateKeyInfo`. -/
def p256Encoding (secret : List Nat) (params : Bool) (point : Option (List Nat)) : List Nat :=
  tlv 0x30 (tlv 0x02 [0] ++ ecAlgorithm ++ tlv 0x04 (ecPrivateKey secret params point))

/-- The DER of an Ed25519 `PrivateKeyInfo`. -/
def ed25519Encoding (secret : List Nat) : List Nat :=
  tlv 0x30 (tlv 0x02 [0] ++ edAlgorithm ++ tlv 0x04 (tlv 0x04 secret))

/-- Octets. -/
def Octets (l : List Nat) : Prop := ∀ o ∈ l, o < 256

/-- A public key an `ECPrivateKey` may carry: absent, or an uncompressed point. -/
def PointShape : Option (List Nat) → Prop
  | none => True
  | some point => point.length = 65 ∧ point.head? = some 4 ∧ Octets point

/-- `der` is a PKCS#8 key of the profile carrying `m`. -/
def Accepted (der : List Nat) (m : Material) : Prop :=
  Octets m.secret ∧ m.secret.length = 32 ∧
  ((m.kind = .ed25519 ∧ m.publicKey = none ∧ der = ed25519Encoding m.secret) ∨
   (m.kind = .p256 ∧ PointShape m.publicKey ∧ ∃ params, der = p256Encoding m.secret params m.publicKey))

end NetCrypto.Pkcs8Spec
