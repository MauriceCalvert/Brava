/-!
Poly1305 as RFC 8439 §2.5 states it (the specification model). Octets
are natural numbers below 256. Written from the RFC only; the Brava
model is `Poly1305Impl.lean`.
-/
namespace NetCrypto.Poly1305Spec

/-- §2.5: the prime `2^130 - 5`. -/
def p : Nat := 2 ^ 130 - 5

/-- §2.5.1 `le_bytes_to_num`: the little-endian number of octets. -/
def leNum : List Nat → Nat
  | [] => 0
  | b :: bs => b + 256 * leNum bs

/-- §2.5.1 `num_to_16_le_bytes`: the low 128 bits as 16 little-endian octets. -/
def leBytes16 (x : Nat) : List Nat := (List.range 16).map fun i => x / 256 ^ i % 256

/-- §2.5.1 `clamp(r)`: `r &= 0x0ffffffc0ffffffc0ffffffc0fffffff`. -/
def clampMask : Nat := 0x0ffffffc0ffffffc0ffffffc0fffffff
def clamp (r : Nat) : Nat := r &&& clampMask

/-- §2.5.1: block `i` (0-based) of the message with the octet `0x01`
appended, as a number. -/
def blockNum (msg : List Nat) (i : Nat) : Nat := leNum ((msg.drop (16 * i)).take 16 ++ [1])

/-- §2.5.1 `poly1305_mac(msg, key)`: `r` the clamped first half of the
key, `s` the second; for each block `a += n; a = (r * a) % p`; then
`a += s` and the low 16 octets. -/
def mac (msg key : List Nat) : List Nat :=
  let r := clamp (leNum (key.take 16))
  let s := leNum ((key.drop 16).take 16)
  let a := (List.range ((msg.length + 15) / 16)).foldl (fun a i => (r * (a + blockNum msg i)) % p) 0
  leBytes16 (a + s)

end NetCrypto.Poly1305Spec
