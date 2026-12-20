import NetCrypto.Sha256Spec

/-!
RSA signature verification of RFC 8017 (PKCS #1 v2.2), written from the
RFC alone, with SHA-256 (FIPS 180-4, `Sha256Spec.sha256`) as the hash:

* §4.1 `I2OSP`, §4.2 `OS2IP`;
* §5.2.2 `RSAVP1`;
* §B.2.1 `MGF1` with SHA-256;
* §9.1.2 `EMSA-PSS-VERIFY` with SHA-256, MGF1-SHA-256 and `sLen = 32`;
* §8.1.2 `RSASSA-PSS-VERIFY`;
* §9.2 `EMSA-PKCS1-v1_5-ENCODE` with SHA-256 (the DigestInfo prefix of
  §9.2 Note 1);
* §8.2.2 `RSASSA-PKCS1-V1_5-VERIFY`.

"Invalid signature", "inconsistent" and every other error are `false`.
Octets are natural numbers below 256.
-/
namespace NetCrypto.RsaSpec

open NetCrypto.Sha256Spec

def hLen : Nat := 32
def sLen : Nat := 32

/-- §4.2 `OS2IP`. -/
def os2ip (X : List Nat) : Nat := X.foldl (fun acc o => acc * 256 + o) 0

/-- §4.1 `I2OSP`: the base-256 digits `x_(xLen-1) … x_0`. -/
def digits (x : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => digits (x / 256) n ++ [x % 256]

def i2osp (x xLen : Nat) : Option (List Nat) :=
  if 256 ^ xLen ≤ x then none else some (digits x xLen)

/-- An RSA public key `(n, e)` (§3.1). -/
structure PublicKey where
  n : Nat
  e : Nat

/-- `k`, the length of `n` in octets. -/
def octetLength (n : Nat) : Nat := (Nat.log2 n + 8) / 8

/-- `modBits`, the length of `n` in bits. -/
def modBits (n : Nat) : Nat := Nat.log2 n + 1

/-- §5.2.2 `RSAVP1`: `none` when `s` is not between 0 and `n - 1`. -/
def rsavp1 (key : PublicKey) (s : Nat) : Option Nat :=
  if s < key.n then some (s ^ key.e % key.n) else none

/-- §B.2.1 `MGF1` with SHA-256. `T` collects
`Hash(mgfSeed || I2OSP(counter, 4))` for `counter = 0 … ⌈maskLen / hLen⌉ - 1`;
the mask is the leading `maskLen` octets. (`maskLen > 2^32 hLen` is
"mask too long": `none`.) -/
def mgf1 (seed : List Nat) (maskLen : Nat) : Option (List Nat) :=
  if 2 ^ 32 * hLen < maskLen then none
  else
    let T := (List.range ((maskLen + hLen - 1) / hLen)).flatMap fun counter =>
      sha256 (seed ++ digits counter 4)
    some (T.take maskLen)

/-- Octet-wise exclusive or. -/
def xorOctets (a b : List Nat) : List Nat := List.zipWith (· ^^^ ·) a b

/-- §9.1.2 `EMSA-PSS-VERIFY(M, EM, emBits)` with SHA-256, MGF1-SHA-256 and
`sLen = 32`: `true` is "consistent". `emLen = ⌈emBits / 8⌉`; `EM` is expected
to have `emLen` octets. Step 1 (the hash input limit, `2^61 - 1` octets
for SHA-256) is a hypothesis of the theorems instead. -/
def emsaPssVerify (M EM : List Nat) (emBits : Nat) : Bool :=
  let emLen := (emBits + 7) / 8
  -- 2. mHash = Hash(M)
  let mHash := sha256 M
  -- 3. emLen < hLen + sLen + 2: inconsistent
  if emLen < hLen + sLen + 2 then false
  -- 4. the rightmost octet of EM is 0xbc
  else if EM.getLast? ≠ some 0xbc then false
  else
    -- 5. maskedDB, H
    let maskedDB := EM.take (emLen - hLen - 1)
    let H := (EM.drop (emLen - hLen - 1)).take hLen
    -- 6. the leftmost 8 emLen - emBits bits of maskedDB are zero
    let zeroBits := 8 * emLen - emBits
    if maskedDB.headD 0 / 2 ^ (8 - zeroBits) ≠ 0 then false
    else
      -- 7. dbMask = MGF(H, emLen - hLen - 1)
      match mgf1 H (emLen - hLen - 1) with
      | none => false
      | some dbMask =>
        -- 8. DB = maskedDB xor dbMask; 9. clear the leftmost bits
        let DB0 := xorOctets maskedDB dbMask
        let DB := (DB0.headD 0 % 2 ^ (8 - zeroBits)) :: DB0.tail
        -- 10. the emLen - hLen - sLen - 2 leftmost octets are zero, then 0x01
        let psLen := emLen - hLen - sLen - 2
        if (DB.take psLen).any (· ≠ 0) || DB.getD psLen 0 ≠ 1 then false
        else
          -- 11. salt: the last sLen octets of DB
          let salt := DB.drop (DB.length - sLen)
          -- 12, 13. M' = 0x00 * 8 || mHash || salt; H' = Hash(M')
          let H' := sha256 (List.replicate 8 0 ++ mHash ++ salt)
          -- 14. consistent exactly when H = H'
          H == H'

/-- §8.1.2 `RSASSA-PSS-VERIFY((n, e), M, S)`. -/
def rsassaPssVerify (key : PublicKey) (M S : List Nat) : Bool :=
  -- 1. length checking
  if S.length ≠ octetLength key.n then false
  else
    -- 2. RSA verification
    match rsavp1 key (os2ip S) with
    | none => false
    | some m =>
      let emLen := (modBits key.n - 1 + 7) / 8
      match i2osp m emLen with
      | none => false
      | some EM =>
        -- 3. EMSA-PSS verification
        emsaPssVerify M EM (modBits key.n - 1)

/-- §9.2 Note 1: the DER prefix of the SHA-256 DigestInfo. -/
def sha256Prefix : List Nat :=
  [0x30, 0x31, 0x30, 0x0d, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x01, 0x05, 0x00,
    0x04, 0x20]

/-- §9.2 `EMSA-PKCS1-v1_5-ENCODE(M, emLen)` with SHA-256. -/
def emsaPkcs1Encode (M : List Nat) (emLen : Nat) : Option (List Nat) :=
  -- 1, 2. H = Hash(M); T = DigestInfo
  let T := sha256Prefix ++ sha256 M
  -- 3. emLen < tLen + 11: "intended encoded message length too short"
  if emLen < T.length + 11 then none
  else
    -- 4, 5. PS = 0xff * (emLen - tLen - 3); EM = 0x00 || 0x01 || PS || 0x00 || T
    some ([0x00, 0x01] ++ List.replicate (emLen - T.length - 3) 0xff ++ [0x00] ++ T)

/-- §8.2.2 `RSASSA-PKCS1-V1_5-VERIFY((n, e), M, S)`. -/
def rsassaPkcs1Verify (key : PublicKey) (M S : List Nat) : Bool :=
  let k := octetLength key.n
  -- 1. length checking
  if S.length ≠ k then false
  else
    -- 2. RSA verification
    match rsavp1 key (os2ip S) with
    | none => false
    | some m =>
      match i2osp m k with
      | none => false
      | some EM =>
        -- 3. EMSA-PKCS1-v1_5 encoding
        match emsaPkcs1Encode M k with
        | none => false
        -- 4. compare
        | some EM' => EM == EM'

/-- The TLS 1.3 profile of the keys (RFC 8446 §4.2.3, Brava R-17-NET-4):
an RSA public key of RFC 8017 §3.1 (`n` odd, `3 ≤ e < n`, `e` odd), with
`n` of at least 2048 bits and at most 1024 octets, and `e < 2^32` (the
peer must not choose the cost of a verification). -/
def ProfileKey (key : PublicKey) : Prop :=
  2 ^ 2047 ≤ key.n ∧ key.n < 2 ^ 8192 ∧ key.n % 2 = 1 ∧ 3 ≤ key.e ∧ key.e < key.n ∧ key.e % 2 = 1 ∧
    key.e < 2 ^ 32

end NetCrypto.RsaSpec
