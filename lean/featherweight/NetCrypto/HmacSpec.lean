import NetCrypto.Sha256Spec

/-!
HMAC-SHA-256 (RFC 2104) and HKDF-SHA-256 (RFC 5869) as the RFCs state
them (the specification model), over the FIPS 180-4 model `sha256`.
Written from the RFCs only; the Brava model is `HmacImpl.lean`.
-/
namespace NetCrypto.HmacSpec
open NetCrypto.Sha256Spec

/-- RFC 2104 §2: the block length `B` of SHA-256 in octets. -/
def B : Nat := 64
/-- RFC 2104 §2: the output length `L` of SHA-256 in octets. -/
def L : Nat := 32

/-- RFC 2104 §3: a key longer than `B` is replaced by its hash. -/
def shortKey (key : List Nat) : List Nat := if key.length > B then sha256 key else key

/-- RFC 2104 §2 step (1): the key padded with zero octets to `B`. -/
def paddedKey (key : List Nat) : List Nat :=
  let k := shortKey key
  k ++ List.replicate (B - k.length) 0

def ipad : Nat := 0x36
def opad : Nat := 0x5C

/-- RFC 2104 §2: `H(K XOR opad, H(K XOR ipad, text))`. -/
def hmac (key text : List Nat) : List Nat :=
  let k := paddedKey key
  sha256 (k.map (· ^^^ opad) ++ sha256 (k.map (· ^^^ ipad) ++ text))

/-! ### RFC 5869 -/

/-- §2.2: `PRK = HMAC-Hash(salt, IKM)`. An absent salt is `HashLen`
zero octets (`extract_absent_salt` shows the empty salt gives the same PRK). -/
def extract (salt ikm : List Nat) : List Nat := hmac salt ikm

/-- §2.3: `T(0)` is empty, `T(i) = HMAC-Hash(PRK, T(i-1) | info | i)`. -/
def T (prk info : List Nat) : Nat → List Nat
  | 0 => []
  | i + 1 => hmac prk (T prk info i ++ info ++ [i + 1])

/-- §2.3: the largest output, `255 * HashLen`. -/
def maxLength : Nat := 255 * L

/-- §2.3: `N = ceil(L / HashLen)`, `OKM` the first `L` octets of
`T(1) | … | T(N)`; an output longer than `255 * HashLen` is refused. -/
def expand (prk info : List Nat) (length : Nat) : Option (List Nat) :=
  if length ≤ maxLength then
    let N := (length + L - 1) / L
    some (((List.range N).flatMap fun i => T prk info (i + 1)).take length)
  else none

end NetCrypto.HmacSpec
