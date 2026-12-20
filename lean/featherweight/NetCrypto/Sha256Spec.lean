/-!
SHA-256 as FIPS 180-4 states it (the specification model).

Words are natural numbers below `2^32`; a message is a list of octets
(natural numbers below 256). Each definition cites the section of
FIPS 180-4 it transcribes. This file is written from the standard only;
the Brava implementation model is `Sha256Impl.lean`.
-/
namespace NetCrypto.Sha256Spec

/-- §3.2: addition modulo `2^32`. -/
def add (x y : Nat) : Nat := (x + y) % 2 ^ 32

/-- §3.2 and §2.2.2: `ROTR^n(x) = (x >> n) ∨ (x << w - n)`, where `<<`
discards the bits shifted past `w = 32`. -/
def rotr (n x : Nat) : Nat := (x >>> n) ||| ((x <<< (32 - n)) % 2 ^ 32)

/-- §2.2.2: `SHR^n(x) = x >> n`. -/
def shr (n x : Nat) : Nat := x >>> n

/-- §2.2.2: the bitwise complement `¬x` of a 32-bit word. -/
def complement (x : Nat) : Nat := (2 ^ 32 - 1) - x

/-- §4.1.2 (4.2). -/
def ch (x y z : Nat) : Nat := (x &&& y) ^^^ (complement x &&& z)
/-- §4.1.2 (4.3). -/
def maj (x y z : Nat) : Nat := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)
/-- §4.1.2 (4.4). -/
def bigSigma0 (x : Nat) : Nat := rotr 2 x ^^^ rotr 13 x ^^^ rotr 22 x
/-- §4.1.2 (4.5). -/
def bigSigma1 (x : Nat) : Nat := rotr 6 x ^^^ rotr 11 x ^^^ rotr 25 x
/-- §4.1.2 (4.6). -/
def smallSigma0 (x : Nat) : Nat := rotr 7 x ^^^ rotr 18 x ^^^ shr 3 x
/-- §4.1.2 (4.7). -/
def smallSigma1 (x : Nat) : Nat := rotr 17 x ^^^ rotr 19 x ^^^ shr 10 x

/-- §4.2.2: the 64 constants `K_0 … K_63`. -/
def K : List Nat := [
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

/-- §5.3.3: the initial hash value `H^(0)`. -/
def H0 : List Nat :=
  [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

/-! ### §5.1.1 Padding, at octet granularity

The message is `l = 8 * len` bits. FIPS appends the bit 1, `k` zero bits
with `k` the smallest non-negative solution of `l + 1 + k ≡ 448 (mod 512)`,
and `l` as a 64-bit big-endian integer. For a whole number of octets the
bit 1 and the next seven zero bits are the octet `0x80`, and the remaining
`k - 7` zero bits are `zeroOctets len` octets. -/

/-- The zero octets after `0x80`: the least `z ≥ 0` with
`len + 1 + z + 8 ≡ 0 (mod 64)`. -/
def zeroOctets (len : Nat) : Nat := (119 - len % 64) % 64

/-- The 64-bit big-endian encoding of `l`. -/
def lengthOctets (l : Nat) : List Nat :=
  [56, 48, 40, 32, 24, 16, 8, 0].map fun s => (l >>> s) % 256

def pad (m : List Nat) : List Nat :=
  m ++ [0x80] ++ List.replicate (zeroOctets m.length) 0 ++ lengthOctets (8 * m.length)

/-! ### §5.2.1 Parsing into 512-bit blocks of sixteen 32-bit words -/

/-- The big-endian word of four octets. -/
def word (b0 b1 b2 b3 : Nat) : Nat := b0 * 2 ^ 24 + b1 * 2 ^ 16 + b2 * 2 ^ 8 + b3

/-- The words of a block, four octets each, in order. -/
def words : List Nat → List Nat
  | b0 :: b1 :: b2 :: b3 :: rest => word b0 b1 b2 b3 :: words rest
  | _ => []

/-- The `n` blocks of 64 octets of a padded message. -/
def blocks : Nat → List Nat → List (List Nat)
  | 0, _ => []
  | n + 1, m => m.take 64 :: blocks n (m.drop 64)

/-! ### §6.2.2 The hash computation -/

/-- Step 1: the message schedule `W_0 … W_63`. `W_t` for `16 ≤ t ≤ 63`
is `σ1(W_{t-2}) + W_{t-7} + σ0(W_{t-15}) + W_{t-16}`. -/
def extend (w : List Nat) : List Nat :=
  let t := w.length
  w ++ [add (add (add (smallSigma1 (w.getD (t - 2) 0)) (w.getD (t - 7) 0))
                  (smallSigma0 (w.getD (t - 15) 0))) (w.getD (t - 16) 0)]

/-- `extend` applied `k` times. -/
def extendTimes : Nat → List Nat → List Nat
  | 0, w => w
  | k + 1, w => extendTimes k (extend w)

def schedule (m : List Nat) : List Nat := extendTimes 48 m

/-- The working variables `a … h`. -/
structure Vars where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  f : Nat
  g : Nat
  h : Nat
deriving DecidableEq, Repr

def Vars.ofList (H : List Nat) : Vars :=
  ⟨H.getD 0 0, H.getD 1 0, H.getD 2 0, H.getD 3 0, H.getD 4 0, H.getD 5 0, H.getD 6 0, H.getD 7 0⟩

def Vars.toList (v : Vars) : List Nat := [v.a, v.b, v.c, v.d, v.e, v.f, v.g, v.h]

/-- Step 3, one round `t` with `K_t` and `W_t`. -/
def round (v : Vars) (k w : Nat) : Vars :=
  let T1 := add (add (add (add v.h (bigSigma1 v.e)) (ch v.e v.f v.g)) k) w
  let T2 := add (bigSigma0 v.a) (maj v.a v.b v.c)
  ⟨add T1 T2, v.a, v.b, v.c, add v.d T1, v.e, v.f, v.g⟩

/-- Step 3: for `t = 0` to `63`, one round with `K_t` and `W_t`. -/
def rounds (W : List Nat) (v : Vars) : Vars :=
  (List.range 64).foldl (fun v t => round v (K.getD t 0) (W.getD t 0)) v

/-- Steps 1–4: one block's update of the hash value: `H_i = a + H_i`, … -/
def compress (H : List Nat) (block : List Nat) : List Nat :=
  let v := rounds (schedule (words block)) (Vars.ofList H)
  List.zipWith add (Vars.toList v) H

/-- The big-endian octets of a 32-bit word. -/
def wordOctets (x : Nat) : List Nat := [24, 16, 8, 0].map fun s => (x >>> s) % 256

/-- The 256-bit message digest `H^(N)_0 ‖ … ‖ H^(N)_7`. -/
def sha256 (m : List Nat) : List Nat :=
  let p := pad m
  ((blocks (p.length / 64) p).foldl compress H0).flatMap wordOctets

end NetCrypto.Sha256Spec
