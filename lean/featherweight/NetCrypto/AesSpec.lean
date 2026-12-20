/-!
AES as FIPS 197 states it (the specification model).

Octets are natural numbers below 256. The state is the list of its sixteen
octets in input order: `s[r, c]` is element `r + 4 c` (§3.4, `s[r, c] =
in[r + 4c]`). A word is a list of four octets. Each definition cites the
section of FIPS 197 it transcribes. This file is written from the standard
only; the Brava implementation model is `AesImpl.lean`.
-/
namespace NetCrypto.AesSpec

/-- §5.1.1, Figure 7: the S-box, `S[16 x + y]` for the hexadecimal row `x`
and column `y`. -/
def sbox : List Nat := [
  0x63, 0x7c, 0x77, 0x7b, 0xf2, 0x6b, 0x6f, 0xc5, 0x30, 0x01, 0x67, 0x2b, 0xfe, 0xd7, 0xab, 0x76,
  0xca, 0x82, 0xc9, 0x7d, 0xfa, 0x59, 0x47, 0xf0, 0xad, 0xd4, 0xa2, 0xaf, 0x9c, 0xa4, 0x72, 0xc0,
  0xb7, 0xfd, 0x93, 0x26, 0x36, 0x3f, 0xf7, 0xcc, 0x34, 0xa5, 0xe5, 0xf1, 0x71, 0xd8, 0x31, 0x15,
  0x04, 0xc7, 0x23, 0xc3, 0x18, 0x96, 0x05, 0x9a, 0x07, 0x12, 0x80, 0xe2, 0xeb, 0x27, 0xb2, 0x75,
  0x09, 0x83, 0x2c, 0x1a, 0x1b, 0x6e, 0x5a, 0xa0, 0x52, 0x3b, 0xd6, 0xb3, 0x29, 0xe3, 0x2f, 0x84,
  0x53, 0xd1, 0x00, 0xed, 0x20, 0xfc, 0xb1, 0x5b, 0x6a, 0xcb, 0xbe, 0x39, 0x4a, 0x4c, 0x58, 0xcf,
  0xd0, 0xef, 0xaa, 0xfb, 0x43, 0x4d, 0x33, 0x85, 0x45, 0xf9, 0x02, 0x7f, 0x50, 0x3c, 0x9f, 0xa8,
  0x51, 0xa3, 0x40, 0x8f, 0x92, 0x9d, 0x38, 0xf5, 0xbc, 0xb6, 0xda, 0x21, 0x10, 0xff, 0xf3, 0xd2,
  0xcd, 0x0c, 0x13, 0xec, 0x5f, 0x97, 0x44, 0x17, 0xc4, 0xa7, 0x7e, 0x3d, 0x64, 0x5d, 0x19, 0x73,
  0x60, 0x81, 0x4f, 0xdc, 0x22, 0x2a, 0x90, 0x88, 0x46, 0xee, 0xb8, 0x14, 0xde, 0x5e, 0x0b, 0xdb,
  0xe0, 0x32, 0x3a, 0x0a, 0x49, 0x06, 0x24, 0x5c, 0xc2, 0xd3, 0xac, 0x62, 0x91, 0x95, 0xe4, 0x79,
  0xe7, 0xc8, 0x37, 0x6d, 0x8d, 0xd5, 0x4e, 0xa9, 0x6c, 0x56, 0xf4, 0xea, 0x65, 0x7a, 0xae, 0x08,
  0xba, 0x78, 0x25, 0x2e, 0x1c, 0xa6, 0xb4, 0xc6, 0xe8, 0xdd, 0x74, 0x1f, 0x4b, 0xbd, 0x8b, 0x8a,
  0x70, 0x3e, 0xb5, 0x66, 0x48, 0x03, 0xf6, 0x0e, 0x61, 0x35, 0x57, 0xb9, 0x86, 0xc1, 0x1d, 0x9e,
  0xe1, 0xf8, 0x98, 0x11, 0x69, 0xd9, 0x8e, 0x94, 0x9b, 0x1e, 0x87, 0xe9, 0xce, 0x55, 0x28, 0xdf,
  0x8c, 0xa1, 0x89, 0x0d, 0xbf, 0xe6, 0x42, 0x68, 0x41, 0x99, 0x2d, 0x0f, 0xb0, 0x54, 0xbb, 0x16]

/-- §5.1.1: the substitution of one octet. -/
def subByte (b : Nat) : Nat := sbox.getD b 0

/-- §4.2.1: `xtime`, multiplication by `x` (`{02}`): a left shift, and if
bit 7 was set, the shifted value (bit 8 dropped) XOR `{1b}`. -/
def xtime (b : Nat) : Nat := if b < 0x80 then 2 * b else (2 * b - 0x100) ^^^ 0x1b

/-- §4.2: multiplication by `{03}` = `{02} ⊕ {01}`. -/
def mul3 (b : Nat) : Nat := xtime b ^^^ b

/-- §5.1.1: `SubBytes`. -/
def subBytes (s : List Nat) : List Nat := s.map subByte

/-- §5.1.2: `ShiftRows`: `s'[r, c] = s[r, (c + r) mod 4]`. -/
def shiftRows (s : List Nat) : List Nat :=
  (List.range 16).map fun i => s.getD (i % 4 + 4 * ((i / 4 + i % 4) % 4)) 0

/-- §5.1.3 (5.6): one column `s0 … s3` of `MixColumns`. -/
def mixColumn (s0 s1 s2 s3 : Nat) : List Nat :=
  [xtime s0 ^^^ mul3 s1 ^^^ s2 ^^^ s3,
   s0 ^^^ xtime s1 ^^^ mul3 s2 ^^^ s3,
   s0 ^^^ s1 ^^^ xtime s2 ^^^ mul3 s3,
   mul3 s0 ^^^ s1 ^^^ s2 ^^^ xtime s3]

/-- §5.1.3: `MixColumns`, column by column. -/
def mixColumns (s : List Nat) : List Nat :=
  (List.range 4).flatMap fun c =>
    mixColumn (s.getD (4 * c) 0) (s.getD (4 * c + 1) 0) (s.getD (4 * c + 2) 0) (s.getD (4 * c + 3) 0)

/-- §5.1.4: `AddRoundKey` with the round key's sixteen octets. -/
def addRoundKey (s k : List Nat) : List Nat := List.zipWith (· ^^^ ·) s k

/-! ### §5.2 Key expansion -/

/-- §5.2: `SubWord`. -/
def subWord (w : List Nat) : List Nat := w.map subByte
/-- §5.2: `RotWord([a0, a1, a2, a3]) = [a1, a2, a3, a0]`. -/
def rotWord (w : List Nat) : List Nat := w.drop 1 ++ w.take 1
/-- Word XOR. -/
def xorWord (a b : List Nat) : List Nat := List.zipWith (· ^^^ ·) a b
/-- §5.2: `Rcon[i] = [x^(i-1), {00}, {00}, {00}]`, `i = 1 … 10`, the powers
of `x` written out. -/
def rconByte : List Nat := [0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80, 0x1b, 0x36]
def rcon (i : Nat) : List Nat := [rconByte.getD (i - 1) 0, 0, 0, 0]

/-- The key as `Nk` words: `w[i] = [key[4i], key[4i+1], key[4i+2], key[4i+3]]`. -/
def keyWords (nk : Nat) (key : List Nat) : List (List Nat) :=
  (List.range nk).map fun i => (key.drop (4 * i)).take 4

/-- §5.2, Figure 11: one iteration of `while (i < Nb * (Nr+1))`, word `i`. -/
def expandWord (nk : Nat) (w : List (List Nat)) (i : Nat) : List (List Nat) :=
  let temp := w.getD (i - 1) []
  let temp :=
    if i % nk = 0 then xorWord (subWord (rotWord temp)) (rcon (i / nk))
    else if nk > 6 ∧ i % nk = 4 then subWord temp
    else temp
  w ++ [xorWord (w.getD (i - nk) []) temp]

/-- §5.2: `KeyExpansion(key, w, Nk)`: the `4 (Nr + 1)` words. -/
def keyExpansion (nk nr : Nat) (key : List Nat) : List (List Nat) :=
  (List.range' nk (4 * (nr + 1) - nk)).foldl (expandWord nk) (keyWords nk key)

/-- §5.1.4: the round key of round `r`: `w[4r] … w[4r + 3]`, as octets. -/
def roundKey (w : List (List Nat)) (r : Nat) : List Nat := ((w.drop (4 * r)).take 4).flatten

/-! ### §5.1 Cipher -/

/-- §5.1, Figure 5: one of the rounds `1 … Nr - 1`. -/
def round (w : List (List Nat)) (s : List Nat) (r : Nat) : List Nat :=
  addRoundKey (mixColumns (shiftRows (subBytes s))) (roundKey w r)

/-- §5.1, Figure 5: `Cipher(in, out, w)` with `Nr` rounds. -/
def cipher (nr : Nat) (input : List Nat) (w : List (List Nat)) : List Nat :=
  let s := addRoundKey input (roundKey w 0)
  let s := (List.range' 1 (nr - 1)).foldl (round w) s
  addRoundKey (shiftRows (subBytes s)) (roundKey w nr)

/-- AES-128: `Nk = 4`, `Nr = 10` (§5, Figure 4). -/
def aes128 (key input : List Nat) : List Nat := cipher 10 input (keyExpansion 4 10 key)

end NetCrypto.AesSpec
