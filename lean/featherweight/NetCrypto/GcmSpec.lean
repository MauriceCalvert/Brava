/-!
GCM as NIST SP 800-38D states it (the specification model), for a
96-bit IV and a 128-bit tag.

Bit strings are lists of octets (natural numbers below 256), first octet
leftmost. A 128-bit block is also read as the integer whose binary
expansion is the block (§6.1: the leftmost bit is the most significant).
The block cipher `CIPH_K` is a parameter `E`. Each definition cites the
section of SP 800-38D it transcribes. This file is written from the
standard only; the Brava implementation model is `GcmImpl.lean`.
-/
namespace NetCrypto.GcmSpec

/-- §6.1 `int(X)`: the integer of an octet string, big-endian. -/
def toNat (xs : List Nat) : Nat := xs.foldl (fun a b => a * 256 + b) 0

/-- §6.1 `[x]_s` for `s = 8 n`: the `n`-octet string of `x` (modulo `2^s`). -/
def ofNat (n x : Nat) : List Nat := (List.range n).map fun i => (x >>> (8 * (n - 1 - i))) % 256

/-- §6.3: `R = 11100001 ‖ 0^120`. -/
def R : Nat := 0xe1 * 2 ^ 120

/-- §6.3, Algorithm 1, steps 3–4 for one `i`: `Z_{i+1}` from `x_i`, and
`V_{i+1} = V_i >> 1`, XOR `R` when `LSB_1(V_i) = 1`. -/
def step (xi : Bool) (zv : Nat × Nat) : Nat × Nat :=
  (if xi then zv.1 ^^^ zv.2 else zv.1, if zv.2 % 2 = 0 then zv.2 >>> 1 else (zv.2 >>> 1) ^^^ R)

/-- §6.3, Algorithm 1: `X • Y` for 128-bit blocks; `x_i` is bit `i` from the
left, that is bit `127 - i` of `int(X)`; `Z_0 = 0`, `V_0 = Y`. -/
def mul (X Y : Nat) : Nat :=
  ((List.range 128).foldl (fun zv i => step (X.testBit (127 - i)) zv) (0, Y)).1

/-- The first `n` 128-bit blocks `X_1 … X_n` of a string. -/
def blocks : Nat → List Nat → List (List Nat)
  | 0, _ => []
  | n + 1, xs => xs.take 16 :: blocks n (xs.drop 16)

/-- §6.4, Algorithm 2: `GHASH_H(X)` for `len(X) = 128 m`: `Y_0 = 0`,
`Y_i = (Y_{i-1} ⊕ X_i) • H`. -/
def ghash (H : Nat) (X : List Nat) : Nat :=
  (blocks (X.length / 16) X).foldl (fun Y Xi => mul (Y ^^^ toNat Xi) H) 0

/-- §6.2: `inc_32(X)` on a 128-bit block: the leftmost 96 bits, then the
rightmost 32 bits plus one modulo `2^32`. -/
def inc32 (X : List Nat) : List Nat := X.take 12 ++ ofNat 4 ((toNat (X.drop 12) + 1) % 2 ^ 32)

/-- §6.5, Algorithm 3, steps 3–7 over `n` blocks from the counter block
`CB`: `Y_i = X_i ⊕ CIPH_K(CB_i)`; the last, partial block `X_n*` is XORed
with `MSB_len(X_n*)(CIPH_K(CB_n))` (the `zipWith` stops at the shorter). -/
def gctrBlocks (E : List Nat → List Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, _ => []
  | n + 1, cb, X => List.zipWith (· ^^^ ·) (X.take 16) (E cb) ++ gctrBlocks E n (inc32 cb) (X.drop 16)

/-- §6.5, Algorithm 3: `GCTR_K(ICB, X)` with `n = ⌈len(X)/128⌉` (empty for
an empty `X`). -/
def gctr (E : List Nat → List Nat) (icb X : List Nat) : List Nat :=
  gctrBlocks E ((X.length + 15) / 16) icb X

/-- The zero block `0^128`. -/
def zeroBlock : List Nat := List.replicate 16 0

/-- §7.1 step 4: `u = 128 ⌈len(C)/128⌉ - len(C)` bits, here in octets. -/
def padLen (n : Nat) : Nat := (16 - n % 16) % 16

/-- §7.1 step 2 for `len(IV) = 96`: `J_0 = IV ‖ 0^31 ‖ 1`. -/
def j0 (iv : List Nat) : List Nat := iv ++ ofNat 4 1

/-- §7.1 steps 1 and 5–6: `H = CIPH_K(0^128)`, `S = GHASH_H(A ‖ 0^v ‖ C ‖ 0^u ‖
[len(A)]_64 ‖ [len(C)]_64)`, `T = MSB_t(GCTR_K(J_0, S))` with `t = 128`. -/
def tag (E : List Nat → List Nat) (iv aad c : List Nat) : List Nat :=
  let H := toNat (E zeroBlock)
  let S := ghash H (aad ++ List.replicate (padLen aad.length) 0 ++ c ++ List.replicate (padLen c.length) 0 ++
    ofNat 8 (8 * aad.length) ++ ofNat 8 (8 * c.length))
  (gctr E (j0 iv) (ofNat 16 S)).take 16

/-- §5.2.1.1 and §7.1 (input requirements): `len(P) ≤ 2^39 - 256`,
`len(A) ≤ 2^64 - 1` (bits); this model fixes `len(IV) = 96`. -/
def supported (iv p aad : List Nat) : Prop :=
  iv.length = 12 ∧ 8 * p.length ≤ 2 ^ 39 - 256 ∧ 8 * aad.length ≤ 2 ^ 64 - 1

/-- §7.1, Algorithm 4: `GCM-AE_K(IV, P, A) = (C, T)`, `C = GCTR_K(inc_32(J_0), P)`. -/
def encrypt (E : List Nat → List Nat) (iv p aad : List Nat) : List Nat × List Nat :=
  let c := gctr E (inc32 (j0 iv)) p
  (c, tag E iv aad c)

/-- §7.2, Algorithm 5: `GCM-AD_K(IV, C, A, T)`: `FAIL` (`none`) for
unsupported lengths or `len(T) ≠ 128`; else `P = GCTR_K(inc_32(J_0), C)`
if `T = T'`, and `FAIL` otherwise. -/
def decrypt (E : List Nat → List Nat) (iv c aad t : List Nat) : Option (List Nat) :=
  if iv.length ≠ 12 ∨ 8 * c.length > 2 ^ 39 - 256 ∨ 8 * aad.length > 2 ^ 64 - 1 ∨ t.length ≠ 16 then none
  else if t = tag E iv aad c then some (gctr E (inc32 (j0 iv)) c) else none

end NetCrypto.GcmSpec
