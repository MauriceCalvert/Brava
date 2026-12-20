/-!
SHA-512 as FIPS 180-4 states it (the specification model).

Words are natural numbers below `2^64`; a message is a list of octets
(natural numbers below 256). Each definition cites the section of
FIPS 180-4 it transcribes. This file is written from the standard only;
the Brava implementation model is `Sha512Impl.lean`.
-/
namespace NetCrypto.Sha512Spec

/-- §3.2: addition modulo `2^64`. -/
def add (x y : Nat) : Nat := (x + y) % 2 ^ 64

/-- §3.2 and §2.2.2: `ROTR^n(x) = (x >> n) ∨ (x << w - n)`, where `<<`
discards the bits shifted past `w = 64`. -/
def rotr (n x : Nat) : Nat := (x >>> n) ||| ((x <<< (64 - n)) % 2 ^ 64)

/-- §2.2.2: `SHR^n(x) = x >> n`. -/
def shr (n x : Nat) : Nat := x >>> n

/-- §2.2.2: the bitwise complement `¬x` of a 64-bit word. -/
def complement (x : Nat) : Nat := (2 ^ 64 - 1) - x

/-- §4.1.3 (4.8). -/
def ch (x y z : Nat) : Nat := (x &&& y) ^^^ (complement x &&& z)
/-- §4.1.3 (4.9). -/
def maj (x y z : Nat) : Nat := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)
/-- §4.1.3 (4.10). -/
def bigSigma0 (x : Nat) : Nat := rotr 28 x ^^^ rotr 34 x ^^^ rotr 39 x
/-- §4.1.3 (4.11). -/
def bigSigma1 (x : Nat) : Nat := rotr 14 x ^^^ rotr 18 x ^^^ rotr 41 x
/-- §4.1.3 (4.12). -/
def smallSigma0 (x : Nat) : Nat := rotr 1 x ^^^ rotr 8 x ^^^ shr 7 x
/-- §4.1.3 (4.13). -/
def smallSigma1 (x : Nat) : Nat := rotr 19 x ^^^ rotr 61 x ^^^ shr 6 x

/-- §4.2.3: the 80 constants `K_0 … K_79`. -/
def K : List Nat := [
  0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc,
  0x3956c25bf348b538, 0x59f111f1b605d019, 0x923f82a4af194f9b, 0xab1c5ed5da6d8118,
  0xd807aa98a3030242, 0x12835b0145706fbe, 0x243185be4ee4b28c, 0x550c7dc3d5ffb4e2,
  0x72be5d74f27b896f, 0x80deb1fe3b1696b1, 0x9bdc06a725c71235, 0xc19bf174cf692694,
  0xe49b69c19ef14ad2, 0xefbe4786384f25e3, 0x0fc19dc68b8cd5b5, 0x240ca1cc77ac9c65,
  0x2de92c6f592b0275, 0x4a7484aa6ea6e483, 0x5cb0a9dcbd41fbd4, 0x76f988da831153b5,
  0x983e5152ee66dfab, 0xa831c66d2db43210, 0xb00327c898fb213f, 0xbf597fc7beef0ee4,
  0xc6e00bf33da88fc2, 0xd5a79147930aa725, 0x06ca6351e003826f, 0x142929670a0e6e70,
  0x27b70a8546d22ffc, 0x2e1b21385c26c926, 0x4d2c6dfc5ac42aed, 0x53380d139d95b3df,
  0x650a73548baf63de, 0x766a0abb3c77b2a8, 0x81c2c92e47edaee6, 0x92722c851482353b,
  0xa2bfe8a14cf10364, 0xa81a664bbc423001, 0xc24b8b70d0f89791, 0xc76c51a30654be30,
  0xd192e819d6ef5218, 0xd69906245565a910, 0xf40e35855771202a, 0x106aa07032bbd1b8,
  0x19a4c116b8d2d0c8, 0x1e376c085141ab53, 0x2748774cdf8eeb99, 0x34b0bcb5e19b48a8,
  0x391c0cb3c5c95a63, 0x4ed8aa4ae3418acb, 0x5b9cca4f7763e373, 0x682e6ff3d6b2b8a3,
  0x748f82ee5defb2fc, 0x78a5636f43172f60, 0x84c87814a1f0ab72, 0x8cc702081a6439ec,
  0x90befffa23631e28, 0xa4506cebde82bde9, 0xbef9a3f7b2c67915, 0xc67178f2e372532b,
  0xca273eceea26619c, 0xd186b8c721c0c207, 0xeada7dd6cde0eb1e, 0xf57d4f7fee6ed178,
  0x06f067aa72176fba, 0x0a637dc5a2c898a6, 0x113f9804bef90dae, 0x1b710b35131c471b,
  0x28db77f523047d84, 0x32caab7b40c72493, 0x3c9ebe0a15c9bebc, 0x431d67c49c100d4c,
  0x4cc5d4becb3e42b6, 0x597f299cfc657e2a, 0x5fcb6fab3ad6faec, 0x6c44198c4a475817]

/-- §5.3.5: the initial hash value `H^(0)`. -/
def H0 : List Nat :=
  [0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
   0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179]

/-! ### §5.1.2 Padding, at octet granularity

The message is `l = 8 * len` bits. FIPS appends the bit 1, `k` zero bits
with `k` the smallest non-negative solution of `l + 1 + k ≡ 896 (mod 1024)`,
and `l` as a 128-bit big-endian integer. For a whole number of octets the
bit 1 and the next seven zero bits are the octet `0x80`, and the remaining
`k - 7` zero bits are `zeroOctets len` octets. -/

/-- The zero octets after `0x80`: the least `z ≥ 0` with
`len + 1 + z + 16 ≡ 0 (mod 128)`. -/
def zeroOctets (len : Nat) : Nat := (239 - len % 128) % 128

/-- The 128-bit big-endian encoding of `l`. -/
def lengthOctets (l : Nat) : List Nat :=
  [120, 112, 104, 96, 88, 80, 72, 64, 56, 48, 40, 32, 24, 16, 8, 0].map fun s => (l >>> s) % 256

def pad (m : List Nat) : List Nat :=
  m ++ [0x80] ++ List.replicate (zeroOctets m.length) 0 ++ lengthOctets (8 * m.length)

/-! ### §5.2.2 Parsing into 1024-bit blocks of sixteen 64-bit words -/

/-- The big-endian word of eight octets. -/
def word (b0 b1 b2 b3 b4 b5 b6 b7 : Nat) : Nat :=
  b0 * 2 ^ 56 + b1 * 2 ^ 48 + b2 * 2 ^ 40 + b3 * 2 ^ 32 + b4 * 2 ^ 24 + b5 * 2 ^ 16 + b6 * 2 ^ 8 + b7

/-- The words of a block, eight octets each, in order. -/
def words : List Nat → List Nat
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest => word b0 b1 b2 b3 b4 b5 b6 b7 :: words rest
  | _ => []

/-- The `n` blocks of 128 octets of a padded message. -/
def blocks : Nat → List Nat → List (List Nat)
  | 0, _ => []
  | n + 1, m => m.take 128 :: blocks n (m.drop 128)

/-! ### §6.4.2 The hash computation -/

/-- Step 1: the message schedule `W_0 … W_79`. `W_t` for `16 ≤ t ≤ 79`
is `σ1(W_{t-2}) + W_{t-7} + σ0(W_{t-15}) + W_{t-16}`. -/
def extend (w : List Nat) : List Nat :=
  let t := w.length
  w ++ [add (add (add (smallSigma1 (w.getD (t - 2) 0)) (w.getD (t - 7) 0))
                  (smallSigma0 (w.getD (t - 15) 0))) (w.getD (t - 16) 0)]

/-- `extend` applied `k` times. -/
def extendTimes : Nat → List Nat → List Nat
  | 0, w => w
  | k + 1, w => extendTimes k (extend w)

def schedule (m : List Nat) : List Nat := extendTimes 64 m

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

/-- Step 3: for `t = 0` to `79`, one round with `K_t` and `W_t`. -/
def rounds (W : List Nat) (v : Vars) : Vars :=
  (List.range 80).foldl (fun v t => round v (K.getD t 0) (W.getD t 0)) v

/-- Steps 1–4: one block's update of the hash value: `H_i = a + H_i`, … -/
def compress (H : List Nat) (block : List Nat) : List Nat :=
  let v := rounds (schedule (words block)) (Vars.ofList H)
  List.zipWith add (Vars.toList v) H

/-- The big-endian octets of a 64-bit word. -/
def wordOctets (x : Nat) : List Nat := [56, 48, 40, 32, 24, 16, 8, 0].map fun s => (x >>> s) % 256

/-- The 512-bit message digest `H^(N)_0 ‖ … ‖ H^(N)_7`. -/
def sha512 (m : List Nat) : List Nat :=
  let p := pad m
  ((blocks (p.length / 128) p).foldl compress H0).flatMap wordOctets

/-- The digest is 64 octets. -/
theorem compress_length (H block : List Nat) (h : H.length = 8) : (compress H block).length = 8 := by
  match H, h with
  | [_, _, _, _, _, _, _, _], _ => rfl

/-- The digest is 64 octets. -/
theorem sha512_length (m : List Nat) : (sha512 m).length = 64 := by
  have key : ∀ (bs : List (List Nat)) (H : List Nat), H.length = 8 → (bs.foldl compress H).length = 8 := by
    intro bs
    induction bs with
    | nil => intro H hH; exact hH
    | cons blk bs ih => intro H hH; exact ih _ (compress_length H blk hH)
  have h := key (blocks ((pad m).length / 128) (pad m)) H0 rfl
  show ((List.foldl compress H0 (blocks ((pad m).length / 128) (pad m))).flatMap wordOctets).length = 64
  generalize List.foldl compress H0 (blocks ((pad m).length / 128) (pad m)) = r at h
  match r, h with
  | [_, _, _, _, _, _, _, _], _ => rfl

end NetCrypto.Sha512Spec
