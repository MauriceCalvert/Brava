import NetCrypto.ChachaSpec
import NetCrypto.Poly1305Spec

/-!
# AEAD_CHACHA20_POLY1305: the RFC 8439 §2.8 model

Written from RFC 8439 §2.6 (`poly1305_key_gen`) and §2.8
(`chacha20_aead_encrypt`), independent of the Brava source. Octets are
`Nat`s below 256. `aeadSeal` is the ciphertext followed by the 16-octet tag
(the TLS 1.3 record layout); `aeadOpen` is the decryption that releases the
plaintext only when the received tag equals the computed one.
-/
namespace NetCrypto.AeadSpec
open NetCrypto.ChachaSpec

/-- §2.8: `pad16(x)`, the zero octets that bring `x` to a multiple of 16. -/
def pad16 (x : List Nat) : List Nat := List.replicate ((16 - x.length % 16) % 16) 0

/-- §2.8: a length as an 8-octet little-endian number. -/
def le64 (n : Nat) : List Nat := (List.range 8).map fun i => n / 256 ^ i % 256

/-- §2.8: `mac_data = aad | pad16(aad) | ciphertext | pad16(ciphertext) |
num_to_8_le_bytes(aad.length) | num_to_8_le_bytes(ciphertext.length)`. -/
def macData (aad ct : List Nat) : List Nat :=
  aad ++ pad16 aad ++ ct ++ pad16 ct ++ le64 aad.length ++ le64 ct.length

/-- §2.6: `poly1305_key_gen`: the first 32 octets of block 0. -/
def otk (key nonce : List Nat) : List Nat := (block key 0 nonce).take 32

/-- §2.8: the tag over `aad` and the ciphertext `ct`. -/
def tag (key nonce ct aad : List Nat) : List Nat := Poly1305Spec.mac (macData aad ct) (otk key nonce)

/-- §2.8 `chacha20_aead_encrypt`: the ciphertext (`chacha20_encrypt` from
counter 1) followed by the tag. -/
def aeadSeal (key nonce plaintext aad : List Nat) : List Nat :=
  let ct := encrypt key 1 nonce plaintext
  ct ++ tag key nonce ct aad

/-- §2.8 decryption: split off the last 16 octets as the received tag;
release the plaintext only when it equals the computed tag. -/
def aeadOpen (key nonce sealed aad : List Nat) : Option (List Nat) :=
  if sealed.length < 16 then none
  else
    let ct := sealed.take (sealed.length - 16)
    if tag key nonce ct aad = sealed.drop (sealed.length - 16) then some (encrypt key 1 nonce ct) else none

end NetCrypto.AeadSpec
