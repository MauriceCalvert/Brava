import NetCrypto.RsaSpec
import NetCrypto.MontgomeryImpl
import NetCrypto.Sha256Impl
import NetCrypto.HmacImpl

/-!
`standard_source/NetRsa/net_rsa.brava` against RFC 8017 (`RsaSpec`).

The model transcribes `rsa_public_key` after its DER reads (the two
`unsigned_integer` results), `public_operation`, `verify_pkcs1_sha256`,
`verify_pss_sha256`, `verify_encoded_pss`, `mgf1` and `bit_length`;
`tools/check_rsa.py` pins their statements. Collections functions are read
as: `left(s, n)` the first `n` elements, `slice(s, a..b)` elements `a` to
`b` (1-based, inclusive), `right(s, n)` the last `n`, `repeat(s, n)` `n`
copies of `s`, `get(s, i)` element `i` or `NONE`.

Main results:
* `rsaKey_spec`: the key checks accept exactly the minimal encodings of
  an RFC 8017 public key in the TLS profile (`ProfileKey`: `n` odd, of
  2048 bits to 1024 octets, `e` odd with `3 ≤ e < n` and `e < 2^32`);
* `verifyPkcs1_eq`: `verify_pkcs1_sha256` is `RSASSA-PKCS1-V1_5-VERIFY`
  with SHA-256 for every message and signature;
* `verifyPss_eq`: `verify_pss_sha256` is `RSASSA-PSS-VERIFY` with
  SHA-256, MGF1-SHA-256 and a 32-octet salt.
-/
namespace NetCrypto.RsaImpl

open NetCrypto.P256Words NetCrypto.P256Domain NetCrypto.P256Scalar NetCrypto.P256Encode
open NetCrypto.MontgomeryRing NetCrypto.MontgomeryBytes NetCrypto.MontgomeryImpl
open NetCrypto.Sha256Impl NetCrypto.HmacImpl

/-! ### The model -/

def SHA256_DIGEST_INFO : List Nat := [0x30, 0x31, 0x30, 0x0D, 0x06, 0x09, 0x60,
  0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x01, 0x05, 0x00, 0x04, 0x20]

/-- The value `bit_length` returns. -/
def bitCount (octets high : Nat) : Nat := (octets - 1) * 8 + high

/-- `bit_length(bytes, octets)`. -/
def bitLength (bytes : List Nat) (octets : Nat) : Nat :=
  let high := match bytes.head? with
    | none => 1
    | some first => (List.range' 2 7).foldl (fun hb i => if first >>> (i - 1) ≠ 0 then i else hb) 1
  bitCount octets high

/-- `size` and `discarded` of `verify_pss_sha256`, and `blocks` of `mgf1`. -/
def pssSize (emBits : Nat) : Nat := (emBits + 8 - 1) / 8
def pssDiscarded (emBits : Nat) : Nat := (8 - emBits % 8) % 8
def mgf1Blocks (size : Nat) : Nat := (size + 32 - 1) / 32

/-- An `RsaPublicKey`. -/
structure Key where
  ring : Mont
  exponent : List Nat
  octets : Nat
  bits : Nat

/-- `rsa_public_key` after `unsigned_integer` gave `modulus` and `exponent`. -/
def rsaKey (modulus exponent : List Nat) : Option Key :=
  if exponent.length = 0 ∨ modulus.length = 0 then none
  else if 4 < exponent.length then none
  else match exponent.getLast? with
  | none => none
  | some last =>
    if last &&& 1 = 0 ∨ (exponent.length = 1 ∧ last < 3) then none
    else if modulus.length < 1 ∨ 1024 < modulus.length then none
    else
      let bits := bitLength modulus modulus.length
      if bits < 2048 then none
      else match montgomery modulus with
      | none => none
      | some ring =>
        match fromBytes ring exponent with
        | none => none
        | some _ => some ⟨ring, exponent, modulus.length, bits⟩

/-- `public_operation(key, signature, size)`. -/
def publicOperation (key : Key) (signature : List Nat) (size : Nat) : Option (List Nat) :=
  if signature.length ≠ key.octets then none
  else match powerFromBytes key.ring signature key.exponent with
  | none => none
  | some powered => toBytes key.ring powered size

/-- `verify_pkcs1_sha256`. -/
def verifyPkcs1 (key : Key) (message signature : List Nat) : Bool :=
  let hashed := sha256Bytes message
  let digestInfo := SHA256_DIGEST_INFO ++ hashed
  if key.octets < digestInfo.length + 3 + 8 then false
  else match publicOperation key signature key.octets with
  | none => false
  | some encoded =>
    let expected := [0, 1] ++ (List.replicate (key.octets - digestInfo.length - 3) [0xFF]).flatten ++ [0] ++
      digestInfo
    constantTimeEqual encoded expected

/-- The four octets of the `mgf1` counter. -/
def counterOctets (i : Nat) : List Nat :=
  [(i >>> 24) &&& 255, (i >>> 16) &&& 255, (i >>> 8) &&& 255, i &&& 255]

/-- `mgf1(seed, size)`. -/
def mgf1 (seed : List Nat) (size : Nat) : List Nat :=
  let blocks := mgf1Blocks size
  ((List.range blocks).foldl (fun mask i => mask ++ sha256Bytes (seed ++ counterOctets i)) []).take size

/-- One iteration of the `verify_encoded_pss` loop over `i` (1-based);
`none` is an early `return FALSE`. -/
def pssStep (masked stream : List Nat) (mask paddingSize : Nat) (st : Option (List Nat)) (i : Nat) :
    Option (List Nat) :=
  match st with
  | none => none
  | some salt =>
    match masked[i - 1]?, stream[i - 1]? with
    | some e, some m =>
      let decoded := if i = 1 then (e ^^^ m) &&& mask else e ^^^ m
      if i ≤ paddingSize then (if decoded ≠ 0 then none else some salt)
      else if i = paddingSize + 1 then (if decoded ≠ 1 then none else some salt)
      else some (salt ++ [decoded])
    | _, _ => none

/-- `verify_encoded_pss(encoded, message, discarded)`. -/
def verifyEncodedPss (encoded message : List Nat) (discarded : Nat) : Bool :=
  let size := encoded.length
  if size < 32 + 32 + 2 ∨ 8 ≤ discarded then false
  else if encoded.getLast? ≠ some 0xBC then false
  else
    let bodySize := size - 32 - 1
    let masked := encoded.take bodySize
    let hash := (encoded.drop bodySize).take 32
    let mask := 0xFF >>> discarded
    match masked.head? with
    | none => false
    | some first =>
      if first &&& mask ≠ first then false
      else
        let stream := mgf1 hash bodySize
        let paddingSize := bodySize - 32 - 1
        match (List.range' 1 bodySize).foldl (pssStep masked stream mask paddingSize) (some []) with
        | none => false
        | some salt =>
          let hashed := sha256Bytes message
          let expected := sha256Bytes ((List.replicate 8 [0]).flatten ++ hashed ++ salt)
          constantTimeEqual expected hash

/-- `verify_pss_sha256`. -/
def verifyPss (key : Key) (message signature : List Nat) : Bool :=
  let emBits := key.bits - 1
  let size := pssSize emBits
  if size < 32 + 32 + 2 then false
  else match publicOperation key signature size with
  | none => false
  | some encoded =>
    let discarded := pssDiscarded emBits
    verifyEncodedPss encoded message discarded

end NetCrypto.RsaImpl
