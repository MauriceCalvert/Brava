import NetCrypto.AesImpl
import NetCrypto.GcmSpec
import NetCrypto.HmacImpl
import NetCrypto.WordLemmas

/-!
The Brava AES-GCM (`standard_source/AesGcmCore/aes_gcm_core.brava`) as a
Lean model, and the proof that it computes SP 800-38D (`GcmSpec.lean`)
with the Brava AES block function (`AesImpl.encryptBlockFixed`), hence
GCM-AES-128 for a key from `aes128_key`.

Loops follow `AesImpl`: `for` loops are `foldl`s over `List.range'`;
`while` loops are `loopWhile` with a fuel at least the number of
iterations. `tools/check_aes_gcm.py` pins the Brava statements and proves
the translated expressions equal to these definitions.

`MAX_LENGTH = 2 ** 32` is the Core bound on every collection's length
(R-07-COLL-6); the theorems assume it for the lists they are given.

Main theorems: `multiplyBlock_eq` (`multiply_block` is `•`, Algorithm 1),
`accumulate_eq` (GHASH), `counterTransform_eq` (GCTR),
`authenticatingTag_eq` (the §7.1 tag), `seal_eq`, `seal_none`,
`openRecord_eq`, `openRecord_wrong_tag`, `openRecord_seal`, and the
AES-128 instances `seal_aes128`, `openRecord_aes128`.
-/
namespace NetCrypto.GcmImpl
open NetCrypto.GcmSpec NetCrypto.AesImpl NetCrypto.WordLemmas

set_option linter.unusedSimpArgs false

/-! ### The Brava functions -/

/-- `GcmBlock`: two 64-bit halves. -/
structure GcmBlock where
  high : Nat
  low : Nat

/-- `MAX_LENGTH`. -/
def maxLength : Nat := 2 ^ 32

/-- `octet_at`: `get(bytes, index)`, else 0. -/
def octetAt (bytes : List Nat) (index : Nat) : Nat := bytes.getD (index - 1) 0

/-- One iteration of `word_bytes`'s loop on `(bytes, value)`. -/
def wordBytesStep (st : List Nat × Nat) : List Nat × Nat := ([st.2 &&& 255] ++ st.1, st.2 >>> 8)

/-- `word_bytes`. -/
def wordBytes (word octets : Nat) : List Nat :=
  (loopWhile (fun st => st.1.length < octets) wordBytesStep octets ([], word)).1

/-- `counter_block`. -/
def counterBlock (nonce : List Nat) (counter : Nat) : List Nat := nonce ++ wordBytes counter 4

/-- One iteration of `read_word`'s loop. -/
def readWordStep (bytes : List Nat) (skip value i : Nat) : Nat :=
  let value := (value &&& 0x00FFFFFFFFFFFFFF) <<< 8
  match bytes[skip + i - 1]? with
  | some octet => value ||| octet
  | none => value

/-- `read_word`. -/
def readWord (bytes : List Nat) (skip : Nat) : Nat := (List.range' 1 8).foldl (readWordStep bytes skip) 0

/-- `read_block`. -/
def readBlock (bytes : List Nat) : GcmBlock := ⟨readWord bytes 0, readWord bytes 8⟩

/-- `xor_block`. -/
def xorBlock (left right : GcmBlock) : GcmBlock := ⟨left.high ^^^ right.high, left.low ^^^ right.low⟩

/-- `xor_bytes`. -/
def xorBytes (message mask : List Nat) : List Nat :=
  (List.range' 1 message.length).foldl (fun output i => output ++ [at1 message i ^^^ at1 mask i]) []

/-- One iteration of `multiply_block`'s inner loop on
`(high, low, rolling_high, rolling_low, bits)`. -/
def mulStep (st : Nat × Nat × Nat × Nat × Nat) : Nat × Nat × Nat × Nat × Nat :=
  let incl := (st.2.2.2.2 >>> 63) &&& 1
  let high := st.1 ^^^ st.2.2.1 * incl
  let low := st.2.1 ^^^ st.2.2.2.1 * incl
  let reduction := 16212958658533785600 * (st.2.2.2.1 &&& 1)
  let carried := (st.2.2.1 &&& 1) <<< 63
  let rollingLow := (st.2.2.2.1 >>> 1) ||| carried
  let rollingHigh := (st.2.2.1 >>> 1) ^^^ reduction
  let bits := (st.2.2.2.2 &&& 9223372036854775807) <<< 1
  (high, low, rollingHigh, rollingLow, bits)

/-- One iteration of `multiply_block`'s outer loop (`half`) on
`(high, low, rolling_high, rolling_low)`. -/
def halfStep (input : GcmBlock) (st : Nat × Nat × Nat × Nat) (half : Nat) : Nat × Nat × Nat × Nat :=
  let bits := if half = 2 then input.low else input.high
  let r := (List.range' 1 64).foldl (fun s _ => mulStep s) (st.1, st.2.1, st.2.2.1, st.2.2.2, bits)
  (r.1, r.2.1, r.2.2.1, r.2.2.2.1)

/-- `multiply_block`. -/
def multiplyBlock (input hashKey : GcmBlock) : GcmBlock :=
  let st := (List.range' 1 2).foldl (halfStep input) (0, 0, hashKey.high, hashKey.low)
  ⟨st.1, st.2.1⟩

/-- `slice(xs, lo..hi)`: elements `lo` to `hi` (1-based, inclusive). -/
def slice (xs : List Nat) (lo hi : Nat) : List Nat := (xs.drop (lo - 1)).take (hi - (lo - 1))

/-- One iteration of `accumulate`'s loop on `(read, state)`. -/
def accStep (hashKey : GcmBlock) (data : List Nat) (st : Nat × GcmBlock) : Nat × GcmBlock :=
  let size := data.length
  let through := if size - st.1 > 16 then st.1 + 16 else size
  let fragment := slice data (st.1 + 1) through
  (through, multiplyBlock (xorBlock st.2 (readBlock fragment)) hashKey)

/-- `accumulate`. -/
def accumulate (hashKey initial : GcmBlock) (data : List Nat) : GcmBlock :=
  (loopWhile (fun st => st.1 < data.length) (accStep hashKey data) (data.length + 1) (0, initial)).2

/-- One iteration of `counter_transform`'s loop on `(output, mask)`. -/
def ctStep (key : List (List Nat)) (nonce data : List Nat) (st : List Nat × List Nat) : List Nat × List Nat :=
  let offset := st.1.length
  let position := offset &&& 15
  let mask := if position = 0 then encryptBlockFixed key (counterBlock nonce (2 + (offset >>> 4))) else st.2
  (st.1 ++ [at1 data (offset + 1) ^^^ octetAt mask (position + 1)], mask)

/-- `counter_transform`. -/
def counterTransform (key : List (List Nat)) (nonce data : List Nat) : List Nat :=
  (loopWhile (fun st => st.1.length < data.length) (ctStep key nonce data) data.length ([], [])).1

/-- `authenticating_tag`. -/
def authenticatingTag (key : List (List Nat)) (nonce associated ciphertext : List Nat) : List Nat :=
  let zeros := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  let hashSubkey := encryptBlockFixed key zeros
  let tagMask := encryptBlockFixed key (counterBlock nonce 1)
  let hashKey := readBlock hashSubkey
  let state := accumulate hashKey ⟨0, 0⟩ associated
  let state := accumulate hashKey state ciphertext
  let lengths : GcmBlock := ⟨associated.length * 8, ciphertext.length * 8⟩
  let final := multiplyBlock (xorBlock state lengths) hashKey
  let tag := wordBytes final.high 8 ++ wordBytes final.low 8
  xorBytes tag tagMask

/-- `seal_fixed`. -/
def sealFixed (key : List (List Nat)) (nonce plaintext associated : List Nat) : List Nat :=
  let ciphertext := counterTransform key nonce plaintext
  ciphertext ++ authenticatingTag key nonce associated ciphertext

/-- `seal`. -/
def gcmSeal (key : List (List Nat)) (nonce plaintext associated : List Nat) : Option (List Nat) :=
  if nonce.length ≠ 12 ∨ plaintext.length > maxLength - 16 then none
  else some (sealFixed key nonce plaintext associated)

/-- `open_record`: `left(sealed, n - 16)` and `right(sealed, 16)`. -/
def openRecord (key : List (List Nat)) (nonce sealed associated : List Nat) : Option (List Nat) :=
  if nonce.length ≠ 12 ∨ sealed.length < 16 then none
  else
    let data := sealed.take (sealed.length - 16)
    let supplied := sealed.drop (sealed.length - 16)
    let tag := authenticatingTag key nonce associated data
    if !HmacImpl.constantTimeEqual supplied tag then none
    else some (counterTransform key nonce data)

/-! ### Words -/

def GcmBlock.val (b : GcmBlock) : Nat := b.high * 2 ^ 64 + b.low

def GcmBlock.Fits (b : GcmBlock) : Prop := b.high < 2 ^ 64 ∧ b.low < 2 ^ 64

theorem xor_split {a b : Nat} (c d : Nat) (hb : b < 2 ^ 64) (hd : d < 2 ^ 64) :
    (a * 2 ^ 64 + b) ^^^ (c * 2 ^ 64 + d) = (a ^^^ c) * 2 ^ 64 + (b ^^^ d) := by
  have hl : b ^^^ d < 2 ^ 64 := Nat.xor_lt_two_pow hb hd
  rw [Nat.add_comm (a * _), Nat.add_comm (c * _), Nat.add_comm (_ * _),
    ← or_mul_eq_add a hb, ← or_mul_eq_add c hd, ← or_mul_eq_add _ hl]
  rw [← shl_eq_mul, ← shl_eq_mul, ← shl_eq_mul]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hi : 64 ≤ i
  · have h1 : b.testBit i = false := Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) hi))
    have h2 : d.testBit i = false := Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le hd (Nat.pow_le_pow_right (by decide) hi))
    simp [h1, h2, hi]
  · simp [hi]

theorem xorBlock_val {x y : GcmBlock} (hx : x.Fits) (hy : y.Fits) :
    (xorBlock x y).val = x.val ^^^ y.val ∧ (xorBlock x y).Fits := by
  refine ⟨(xor_split _ _ hx.2 hy.2).symm, Nat.xor_lt_two_pow hx.1 hy.1, Nat.xor_lt_two_pow hx.2 hy.2⟩

/-! ### `multiply_block` is Algorithm 1 -/

/-- The impl state `(high, low, rolling_high, rolling_low, _)` holds the
words of `Z` and `V`. -/
def Rel (st : Nat × Nat × Nat × Nat × Nat) (zv : Nat × Nat) : Prop :=
  st.1 < 2 ^ 64 ∧ st.2.1 < 2 ^ 64 ∧ st.2.2.1 < 2 ^ 64 ∧ st.2.2.2.1 < 2 ^ 64 ∧
    zv.1 = st.1 * 2 ^ 64 + st.2.1 ∧ zv.2 = st.2.2.1 * 2 ^ 64 + st.2.2.2.1

theorem and_one (x : Nat) : x &&& 1 = x % 2 := mask_eq_mod x 1

theorem include_eq (bits : Nat) : (bits >>> 63) &&& 1 = if bits.testBit 63 then 1 else 0 := by
  rw [and_one, shr_eq_div, Nat.testBit_eq_decide_div_mod_eq]
  have := Nat.mod_lt (bits / 2 ^ 63) (show 0 < 2 by decide)
  by_cases h : bits / 2 ^ 63 % 2 = 1 <;> simp [h] <;> omega

theorem zstep {z1 z2 rh rl : Nat} (xi : Bool) (h1 : z1 < 2 ^ 64) (h2 : z2 < 2 ^ 64) (h3 : rh < 2 ^ 64)
    (h4 : rl < 2 ^ 64) :
    (if xi then (z1 * 2 ^ 64 + z2) ^^^ (rh * 2 ^ 64 + rl) else z1 * 2 ^ 64 + z2) =
      (z1 ^^^ rh * (if xi then 1 else 0)) * 2 ^ 64 + (z2 ^^^ rl * (if xi then 1 else 0)) ∧
    z1 ^^^ rh * (if xi then 1 else 0) < 2 ^ 64 ∧ z2 ^^^ rl * (if xi then 1 else 0) < 2 ^ 64 := by
  cases xi
  · simp [h1, h2]
  · simp [xor_split _ _ h2 h4, Nat.xor_lt_two_pow h1 h3, Nat.xor_lt_two_pow h2 h4]

theorem vstep {rh rl : Nat} (h3 : rh < 2 ^ 64) (h4 : rl < 2 ^ 64) :
    (if (rh * 2 ^ 64 + rl) % 2 = 0 then (rh * 2 ^ 64 + rl) >>> 1 else ((rh * 2 ^ 64 + rl) >>> 1) ^^^ R) =
      ((rh >>> 1) ^^^ 16212958658533785600 * (rl &&& 1)) * 2 ^ 64 + ((rl >>> 1) ||| ((rh &&& 1) <<< 63)) ∧
    (rh >>> 1) ^^^ 16212958658533785600 * (rl &&& 1) < 2 ^ 64 ∧ (rl >>> 1) ||| ((rh &&& 1) <<< 63) < 2 ^ 64 := by
  have hv : (rh * 2 ^ 64 + rl) % 2 = rl % 2 := by omega
  have hs : (rh * 2 ^ 64 + rl) >>> 1 = (rh / 2) * 2 ^ 64 + (rl / 2 + rh % 2 * 2 ^ 63) := by
    rw [shr_eq_div]; omega
  have hl : (rl >>> 1) ||| ((rh &&& 1) <<< 63) = rl / 2 + rh % 2 * 2 ^ 63 := by
    rw [and_one, shl_eq_mul, shr_eq_div, or_mul_eq_add _ (by omega)]
  rw [hv, hs, hl, and_one, shr_eq_div]
  have rlo : rl % 2 = 0 ∨ rl % 2 = 1 := by omega
  rcases rlo with e | e
  · simp only [e, ↓reduceIte, Nat.mul_zero, Nat.xor_zero]
    exact ⟨trivial, by omega, by omega⟩
  · simp only [e, Nat.one_ne_zero, ↓reduceIte, Nat.mul_one]
    refine ⟨?_, Nat.xor_lt_two_pow (by omega) (by decide), by omega⟩
    rw [show R = 16212958658533785600 * 2 ^ 64 + 0 from rfl, xor_split _ _ (by omega) (by decide),
      Nat.xor_zero]

theorem mulStep_rel (st : Nat × Nat × Nat × Nat × Nat) (zv : Nat × Nat) (h : Rel st zv) :
    Rel (mulStep st) (step (st.2.2.2.2.testBit 63) zv) ∧
      (mulStep st).2.2.2.2 = st.2.2.2.2 % 2 ^ 63 * 2 := by
  obtain ⟨z1, z2, rh, rl, bits⟩ := st
  obtain ⟨zz, vv⟩ := zv
  obtain ⟨h1, h2, h3, h4, rfl, rfl⟩ := h
  simp only at h1 h2 h3 h4
  obtain ⟨ez, bz1, bz2⟩ := zstep (bits.testBit 63) h1 h2 h3 h4
  obtain ⟨ev, bv1, bv2⟩ := vstep h3 h4
  refine ⟨?_, ?_⟩
  · simp only [mulStep, include_eq, step]
    exact ⟨bz1, bz2, bv1, bv2, ez, ev⟩
  · simp only [mulStep, shl_eq_mul, show (9223372036854775807 : Nat) = 2 ^ 63 - 1 from rfl, mask_eq_mod]

theorem bits_next (x : Nat) : x % 2 ^ 64 % 2 ^ 63 * 2 = x * 2 % 2 ^ 64 := by
  rw [Nat.mod_mod_of_dvd _ (by decide), show (2 : Nat) ^ 64 = 2 ^ 63 * 2 from rfl, Nat.mul_mod_mul_right]

theorem bit_track (b k : Nat) (hk : k ≤ 63) : ((b * 2 ^ k) % 2 ^ 64).testBit 63 = b.testBit (63 - k) := by
  rw [Nat.testBit_mod_two_pow, ← shl_eq_mul, Nat.testBit_shiftLeft]
  simp [hk]

theorem half_run (b : Nat) (hb : b < 2 ^ 64) (st : Nat × Nat × Nat × Nat × Nat) (zv : Nat × Nat)
    (hr : Rel st zv) (hs : st.2.2.2.2 = b) : ∀ n, n ≤ 64 →
    Rel ((List.range' 1 n).foldl (fun s _ => mulStep s) st)
        ((List.range n).foldl (fun zv i => step (b.testBit (63 - i)) zv) zv) ∧
      ((List.range' 1 n).foldl (fun s _ => mulStep s) st).2.2.2.2 = b * 2 ^ n % 2 ^ 64
  | 0, _ => ⟨hr, by simp [hs, Nat.mod_eq_of_lt hb]⟩
  | n + 1, hn => by
    obtain ⟨r1, r2⟩ := half_run b hb st zv hr hs n (by omega)
    rw [List.range'_1_concat, List.foldl_append, List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    obtain ⟨m1, m2⟩ := mulStep_rel _ _ r1
    rw [r2, bit_track b n (by omega)] at m1
    refine ⟨m1, ?_⟩
    rw [m2, r2, bits_next, Nat.mul_assoc, ← Nat.pow_succ]

theorem foldl_ext {α β : Type} (f g : α → β → α) : ∀ (l : List β) (a : α),
    (∀ a x, x ∈ l → f a x = g a x) → l.foldl f a = l.foldl g a
  | [], _, _ => rfl
  | x :: l, a, h => by
    simp only [List.foldl_cons, h a x (by simp)]
    exact foldl_ext f g l _ (fun a y hy => h a y (by simp [hy]))

theorem testBit_high {hi lo i : Nat} (hlo : lo < 2 ^ 64) (hi64 : i < 64) :
    (hi * 2 ^ 64 + lo).testBit (127 - i) = hi.testBit (63 - i) := by
  rw [Nat.add_comm, ← or_mul_eq_add hi hlo, ← shl_eq_mul, Nat.testBit_or, Nat.testBit_shiftLeft,
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlo (Nat.pow_le_pow_right (by decide) (by omega)))]
  simp only [Bool.false_or, show 127 - i ≥ 64 by omega, decide_true, Bool.true_and]
  congr 1; omega

theorem testBit_low {hi lo j : Nat} (hlo : lo < 2 ^ 64) (hj : j < 64) :
    (hi * 2 ^ 64 + lo).testBit (127 - (64 + j)) = lo.testBit (63 - j) := by
  rw [Nat.add_comm, ← or_mul_eq_add hi hlo, ← shl_eq_mul, Nat.testBit_or, Nat.testBit_shiftLeft,
    show 127 - (64 + j) = 63 - j by omega]
  simp [show ¬ (63 - j ≥ 64) by omega]

/-- `multiply_block` is SP 800-38D Algorithm 1 on the 128-bit values
`high · 2^64 + low` of its operands. -/
theorem multiplyBlock_eq (x y : GcmBlock) (hx : x.Fits) (hy : y.Fits) :
    (multiplyBlock x y).val = mul x.val y.val ∧ (multiplyBlock x y).Fits := by
  have e2 : List.range' 1 2 = [1, 2] := rfl
  simp only [multiplyBlock, e2, List.foldl_cons, List.foldl_nil, halfStep, show ¬ ((1 : Nat) = 2) by decide,
    ↓reduceIte]
  have r0 : Rel (0, 0, y.high, y.low, x.high) (0, y.val) := ⟨Nat.two_pow_pos 64, Nat.two_pow_pos 64, hy.1, hy.2, by simp, rfl⟩
  obtain ⟨a1, -⟩ := half_run x.high hx.1 _ _ r0 rfl 64 (by omega)
  generalize (List.range' 1 64).foldl (fun s _ => mulStep s) (0, 0, y.high, y.low, x.high) = r at a1
  have r1 : Rel (r.1, r.2.1, r.2.2.1, r.2.2.2.1, x.low)
      ((List.range 64).foldl (fun zv i => step (x.high.testBit (63 - i)) zv) (0, y.val)) := a1
  obtain ⟨a2, -⟩ := half_run x.low hx.2 _ _ r1 rfl 64 (by omega)
  generalize (List.range' 1 64).foldl (fun s _ => mulStep s) (r.1, r.2.1, r.2.2.1, r.2.2.2.1, x.low) = q at a2
  obtain ⟨q1, q2, -, -, hz, -⟩ := a2
  refine ⟨?_, q1, q2⟩
  have h1 : (List.range 64).foldl (fun zv i => step (x.val.testBit (127 - i)) zv) (0, y.val) =
      (List.range 64).foldl (fun zv i => step (x.high.testBit (63 - i)) zv) (0, y.val) :=
    foldl_ext _ _ _ _ (fun a i hi => by rw [GcmBlock.val, testBit_high hx.2 (List.mem_range.mp hi)])
  have h2 : ∀ a, (List.range 64).foldl (fun zv i => step (x.val.testBit (127 - (64 + i))) zv) a =
      (List.range 64).foldl (fun zv i => step (x.low.testBit (63 - i)) zv) a := fun a =>
    foldl_ext _ _ _ _ (fun a i hi => by rw [GcmBlock.val, testBit_low hx.2 (List.mem_range.mp hi)])
  rw [mul, show (128 : Nat) = 64 + 64 from rfl, List.range_add, List.foldl_append, List.foldl_map]
  simp only [h1, h2]
  exact hz.symm

/-! ### Octet strings and integers -/

theorem toNat_foldl : ∀ (xs : List Nat) (a : Nat),
    xs.foldl (fun a b => a * 256 + b) a = a * 256 ^ xs.length + toNat xs
  | [], a => by simp [toNat]
  | b :: xs, a => by
    have h1 := toNat_foldl xs (a * 256 + b)
    have h2 := toNat_foldl xs (0 * 256 + b)
    simp only [List.foldl_cons, toNat] at h1 h2 ⊢
    rw [h1, h2, List.length_cons, Nat.pow_succ']
    simp only [Nat.zero_mul, Nat.zero_add, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

theorem toNat_append (xs ys : List Nat) : toNat (xs ++ ys) = toNat xs * 256 ^ ys.length + toNat ys := by
  rw [toNat, List.foldl_append]; exact toNat_foldl ys _

theorem toNat_cons (b : Nat) (xs : List Nat) : toNat (b :: xs) = b * 256 ^ xs.length + toNat xs := by
  rw [show b :: xs = [b] ++ xs from rfl, toNat_append]
  simp [toNat]

theorem toNat_lt : ∀ {xs : List Nat}, Octets xs → toNat xs < 256 ^ xs.length
  | [], _ => by simp [toNat]
  | b :: xs, h => by
    have hb : b < 256 := h b (by simp)
    have := toNat_lt (xs := xs) (fun c hc => h c (by simp [hc]))
    rw [toNat_cons, List.length_cons, Nat.pow_succ']
    have : (b + 1) * 256 ^ xs.length ≤ 256 * 256 ^ xs.length := Nat.mul_le_mul_right _ hb
    rw [Nat.add_mul] at this
    omega

theorem ofNat_length (n x : Nat) : (ofNat n x).length = n := by simp [ofNat]

theorem ofNat_octets (n x : Nat) : Octets (ofNat n x) := by
  intro b hb
  simp only [ofNat, List.mem_map] at hb
  obtain ⟨_, _, rfl⟩ := hb
  exact Nat.mod_lt _ (by decide)

theorem ofNat_succ (n x : Nat) : ofNat (n + 1) x = (x >>> (8 * n)) % 256 :: ofNat n x := by
  rw [ofNat, List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map, ofNat, Nat.add_sub_cancel, Nat.sub_zero]
  congr 1
  apply List.map_congr_left
  intro i hi
  simp only [Function.comp_apply, List.mem_range] at hi ⊢
  congr 3; omega

theorem toNat_ofNat : ∀ n x, toNat (ofNat n x) = x % 256 ^ n
  | 0, x => by simp [ofNat, toNat, Nat.mod_one]
  | n + 1, x => by
    rw [ofNat_succ, toNat_cons, toNat_ofNat n x, ofNat_length, shr_eq_div, Nat.pow_mul,
      show (2 : Nat) ^ 8 = 256 from rfl, Nat.pow_succ, Nat.mod_mul]
    rw [Nat.mul_comm]; omega

theorem ofNat_mod (n x : Nat) : ofNat n (x % 256 ^ n) = ofNat n x := by
  simp only [ofNat]
  apply List.map_congr_left
  intro i hi
  simp only [List.mem_range] at hi
  rw [show (256 : Nat) ^ n = 2 ^ (8 * n) by rw [Nat.pow_mul],
    show (256 : Nat) = 2 ^ 8 from rfl]
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hj : j < 8
  · have : 8 * (n - 1 - i) + j < 8 * n := by omega
    simp [hj, this]
  · simp [hj]

theorem ofNat_split (n m x : Nat) : ofNat (n + m) x = ofNat n (x >>> (8 * m)) ++ ofNat m x := by
  induction n with
  | zero => simp [ofNat]
  | succ n ih =>
    rw [show n + 1 + m = (n + m) + 1 by omega, ofNat_succ, ih, ofNat_succ, ← Nat.shiftRight_add]
    simp only [List.cons_append]
    congr 3; omega

theorem ofNat_halves {h l : Nat} (hl : l < 2 ^ 64) : ofNat 16 (h * 2 ^ 64 + l) = ofNat 8 h ++ ofNat 8 l := by
  rw [show 16 = 8 + 8 from rfl, ofNat_split, shr_eq_div, show 8 * 8 = 64 from rfl,
    Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos 64), Nat.div_eq_of_lt hl, Nat.zero_add,
    ← ofNat_mod 8 (l + h * 2 ^ 64), show (256 : Nat) ^ 8 = 2 ^ 64 from rfl, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt hl]

/-! ### `word_bytes`, `read_word`, `read_block`, `xor_bytes` -/

theorem wordBytes_loop (w n : Nat) : ∀ fuel k, k ≤ n → n - k ≤ fuel →
    (loopWhile (fun st => decide (st.1.length < n)) wordBytesStep fuel (ofNat k w, w >>> (8 * k))).1 =
      ofNat n w
  | 0, k, h1, h2 => by
    rw [show k = n by omega]; rfl
  | fuel + 1, k, h1, h2 => by
    rw [loopWhile]
    by_cases hk : k < n
    · rw [if_pos (by simpa [ofNat_length] using hk)]
      have e : wordBytesStep (ofNat k w, w >>> (8 * k)) = (ofNat (k + 1) w, w >>> (8 * (k + 1))) := by
        simp only [wordBytesStep, ofNat_succ, show (255 : Nat) = 2 ^ 8 - 1 from rfl, mask_eq_mod,
          ← Nat.shiftRight_add, Nat.mul_succ]
        rfl
      rw [e]
      exact wordBytes_loop w n fuel (k + 1) (by omega) (by omega)
    · rw [if_neg (by simpa [ofNat_length] using hk), show k = n by omega]

/-- `word_bytes(word, n)` is the `n`-octet big-endian string `[word]_{8n}`. -/
theorem wordBytes_eq (w n : Nat) : wordBytes w n = ofNat n w := by
  have := wordBytes_loop w n n 0 (by omega) (by omega)
  simpa [ofNat, wordBytes] using this

theorem readWord_run (bytes : List Nat) (hb : Octets bytes) (skip : Nat) : ∀ k, k ≤ 8 →
    (List.range' 1 k).foldl (readWordStep bytes skip) 0 =
      toNat ((List.range k).map fun i => bytes.getD (skip + i) 0)
  | 0, _ => rfl
  | k + 1, hk => by
    rw [List.range'_1_concat, List.foldl_append, List.range_succ, List.map_append, toNat_append,
      readWord_run bytes hb skip k (by omega)]
    have hlt := toNat_lt (xs := (List.range k).map fun i => bytes.getD (skip + i) 0)
      (fun b hb' => by
        simp only [List.mem_map] at hb'
        obtain ⟨_, _, rfl⟩ := hb'
        exact getD_lt hb _)
    simp only [List.length_map, List.length_range] at hlt
    generalize toNat ((List.range k).map fun i => bytes.getD (skip + i) 0) = v at hlt ⊢
    have hv : v < 2 ^ 56 := Nat.lt_of_lt_of_le hlt (by
      rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega))
    simp only [List.foldl_cons, List.foldl_nil, readWordStep, List.map_cons, List.map_nil, List.length_singleton,
      Nat.pow_one, show (72057594037927935 : Nat) = 2 ^ 56 - 1 from rfl, mask_eq_mod, Nat.mod_eq_of_lt hv,
      shl_eq_mul, show skip + (1 + k) - 1 = skip + k by omega]
    simp only [toNat, List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add]
    rw [List.getD_eq_getElem?_getD]
    cases h : bytes[skip + k]? with
    | none => simp
    | some o =>
      have ho : o < 256 := hb o (List.mem_of_getElem? h)
      simp only [Option.getD_some]
      exact mul_or_eq_add (k := 8) v ho

/-- The zero-padded first block of a string: octet `i < 16`, or 0. -/
def blockOf (b : List Nat) : List Nat := (List.range 16).map fun i => b.getD i 0

theorem readBlock_val (b : List Nat) (hb : Octets b) :
    (readBlock b).val = toNat (blockOf b) ∧ (readBlock b).Fits := by
  have r0 := readWord_run b hb 0 8 (by omega)
  have r8 := readWord_run b hb 8 8 (by omega)
  have oct : ∀ s, Octets ((List.range 8).map fun i => b.getD (s + i) 0) := fun s c hc => by
    simp only [List.mem_map] at hc
    obtain ⟨_, _, rfl⟩ := hc
    exact getD_lt hb _
  have l0 := toNat_lt (oct 0)
  have l8 := toNat_lt (oct 8)
  simp only [List.length_map, List.length_range, show (256 : Nat) ^ 8 = 2 ^ 64 from rfl] at l0 l8
  refine ⟨?_, ?_, ?_⟩
  · simp only [GcmBlock.val, readBlock, readWord, r0, r8, blockOf]
    rw [show (16 : Nat) = 8 + 8 from rfl, List.range_add, List.map_append, toNat_append, List.map_map]
    simp only [List.length_map, List.length_range, show (256 : Nat) ^ 8 = 2 ^ 64 from rfl, Nat.zero_add]
    rfl
  · simp only [readBlock, readWord, r0]; exact l0
  · simp only [readBlock, readWord, r8]; exact l8

theorem foldl_append_range (f : Nat → Nat) : ∀ n,
    (List.range' 1 n).foldl (fun out i => out ++ [f i]) [] = (List.range n).map fun i => f (i + 1)
  | 0 => rfl
  | n + 1 => by
    rw [List.range'_1_concat, List.foldl_append, foldl_append_range f n, List.range_succ, List.map_append]
    simp [Nat.add_comm]

theorem xorBytes_eq (m k : List Nat) (h : m.length ≤ k.length) : xorBytes m k = List.zipWith (· ^^^ ·) m k := by
  rw [xorBytes, foldl_append_range]
  apply List.ext_getElem (by simp; omega)
  intro i h1 h2
  simp only [List.length_map, List.length_range] at h1
  simp [at1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem (show i < k.length by omega)]

/-! ### `accumulate` is GHASH -/

/-- GHASH from a given `Y_0` (Algorithm 2 with `Y_0` a parameter). -/
def ghashFrom (H Y : Nat) (X : List Nat) : Nat :=
  (blocks (X.length / 16) X).foldl (fun Y Xi => mul (Y ^^^ toNat Xi) H) Y

theorem ghash_eq_from (H : Nat) (X : List Nat) : ghash H X = ghashFrom H 0 X := rfl

theorem blocks_eq : ∀ n (xs : List Nat), blocks n xs = (List.range n).map fun j => (xs.drop (16 * j)).take 16
  | 0, _ => rfl
  | n + 1, xs => by
    rw [blocks, blocks_eq n, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, Nat.mul_zero, List.drop_zero, List.drop_drop]
    congr 1
    apply List.map_congr_left
    intro j _
    simp only [Function.comp_apply]
    congr 2; omega

theorem blocks_append : ∀ n m (xs ys : List Nat), xs.length = 16 * n →
    blocks (n + m) (xs ++ ys) = blocks n xs ++ blocks m ys
  | 0, m, xs, ys, h => by
    rw [List.length_eq_zero_iff.mp h]; simp [blocks]
  | n + 1, m, xs, ys, h => by
    rw [show n + 1 + m = (n + m) + 1 by omega, blocks, blocks, List.take_append_of_le_length (by omega),
      List.drop_append_of_le_length (by omega), blocks_append n m _ _ (by simp; omega)]
    rfl

theorem ghashFrom_append (H Y : Nat) (xs ys : List Nat) (h : xs.length % 16 = 0) :
    ghashFrom H Y (xs ++ ys) = ghashFrom H (ghashFrom H Y xs) ys := by
  simp only [ghashFrom, List.length_append]
  rw [show (xs.length + ys.length) / 16 = xs.length / 16 + ys.length / 16 by omega,
    blocks_append _ _ _ _ (by omega), List.foldl_append]

theorem ghashFrom_block (H Y : Nat) (b : List Nat) (h : b.length = 16) :
    ghashFrom H Y b = mul (Y ^^^ toNat b) H := by
  simp [ghashFrom, h, blocks, List.take_of_length_le (show b.length ≤ 16 by omega)]

/-- The zero-padded string the spec hashes for a field. -/
def padded (d : List Nat) : List Nat := d ++ List.replicate (padLen d.length) 0

theorem padded_length (d : List Nat) : (padded d).length = 16 * ((d.length + 15) / 16) := by
  simp only [padded, List.length_append, List.length_replicate, padLen]; omega

theorem octets_sub {xs ys : List Nat} (h : Octets xs) (hs : ∀ x ∈ ys, x ∈ xs) : Octets ys :=
  fun x hx => h x (hs x hx)

theorem fragment_block (d : List Nat) (r : Nat) (hr : r < d.length) (h16 : r % 16 = 0) :
    blockOf ((d.drop r).take ((if d.length - r > 16 then r + 16 else d.length) - r)) =
      ((padded d).drop r).take 16 := by
  have hpl := padded_length d
  apply List.ext_getElem?
  intro i
  simp only [blockOf, List.getElem?_map, List.getElem?_take, List.getElem?_drop]
  by_cases hi : i < 16
  · rw [List.getElem?_range hi]
    simp only [Option.map_some, hi, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_take,
      List.getElem?_drop, padded]
    by_cases hd : r + i < d.length
    · rw [List.getElem?_append_left hd, if_pos (by split <;> omega), List.getElem?_eq_getElem hd]
      rfl
    · rw [List.getElem?_append_right (by omega), List.getElem?_replicate,
        if_pos (show r + i - d.length < padLen d.length by simp only [padLen]; omega)]
      split
      · simp [List.getElem?_eq_none (show d.length ≤ r + i by omega)]
      · rw [if_neg (by omega)]; rfl
  · rw [List.getElem?_eq_none (by simp; omega)]
    simp [hi]

theorem accumulate_run (H : GcmBlock) (hH : H.Fits) (d : List Nat) (hd : Octets d) :
    ∀ fuel j (s : GcmBlock), j ≤ (d.length + 15) / 16 → (d.length + 15) / 16 - j ≤ fuel → s.Fits →
      let r := (loopWhile (fun st => decide (st.1 < d.length)) (accStep H d) fuel (min (16 * j) d.length, s)).2
      r.val = (List.range' j ((d.length + 15) / 16 - j)).foldl
          (fun Y k => mul (Y ^^^ toNat (((padded d).drop (16 * k)).take 16)) H.val) s.val ∧ r.Fits
  | 0, j, s, h1, h2, hs => by
    simp only [loopWhile, show (d.length + 15) / 16 - j = 0 by omega, List.range'_zero, List.foldl_nil]
    exact ⟨by trivial, hs⟩
  | fuel + 1, j, s, h1, h2, hs => by
    simp only [loopWhile]
    by_cases hj : j < (d.length + 15) / 16
    · have hlt : min (16 * j) d.length < d.length := by omega
      rw [if_pos (by simpa using hlt)]
      have hmin : min (16 * j) d.length = 16 * j := by omega
      have frag := fragment_block d (16 * j) (by omega) (by omega)
      have ho : Octets ((d.drop (16 * j)).take ((if d.length - 16 * j > 16 then 16 * j + 16 else d.length) - 16 * j)) :=
        octets_sub hd (fun x hx => List.mem_of_mem_drop (List.mem_of_mem_take hx))
      obtain ⟨rv, rf⟩ := readBlock_val _ ho
      obtain ⟨xv, xf⟩ := xorBlock_val hs rf
      obtain ⟨mv, mf⟩ := multiplyBlock_eq _ _ xf hH
      have e : accStep H d (min (16 * j) d.length, s) =
          (min (16 * (j + 1)) d.length, multiplyBlock (xorBlock s (readBlock
            ((d.drop (16 * j)).take ((if d.length - 16 * j > 16 then 16 * j + 16 else d.length) - 16 * j)))) H) := by
        simp only [accStep, hmin, slice, Nat.add_sub_cancel]
        congr 1
        split <;> omega
      rw [e]
      obtain ⟨iv, ifits⟩ := accumulate_run H hH d hd fuel (j + 1) _ (by omega) (by omega) mf
      refine ⟨?_, ifits⟩
      rw [iv, show (d.length + 15) / 16 - j = ((d.length + 15) / 16 - (j + 1)) + 1 by omega,
        List.range'_succ, List.foldl_cons, mv, xv, rv, frag]
    · rw [if_neg (by simp; omega), show (d.length + 15) / 16 - j = 0 by omega]
      exact ⟨by trivial, hs⟩

/-- `accumulate` folds GHASH over the data zero-padded to whole blocks. -/
theorem accumulate_eq (H initial : GcmBlock) (hH : H.Fits) (hi : initial.Fits) (d : List Nat) (hd : Octets d) :
    (accumulate H initial d).val = ghashFrom H.val initial.val (padded d) ∧ (accumulate H initial d).Fits := by
  obtain ⟨v, f⟩ := accumulate_run H hH d hd (d.length + 1) 0 initial (by omega) (by omega) hi
  simp only [Nat.mul_zero, Nat.zero_le, Nat.min_eq_left, Nat.sub_zero] at v f
  refine ⟨?_, f⟩
  rw [accumulate, v, ghashFrom, blocks_eq, padded_length, Nat.mul_div_cancel_left _ (by decide), List.foldl_map,
    List.range_eq_range']

/-! ### `counter_transform` is GCTR -/

/-- The block function of an expanded key maps blocks to blocks. -/
def KeyOk (key : List (List Nat)) : Prop := ∀ b, Block b → Block (encryptBlockFixed key b)

theorem keyOk_of (nr : Nat) (keys : List (List Nat)) (hn : keys.length = nr + 1) (h1 : 1 ≤ nr)
    (hk : ∀ k ∈ keys, Block k) : KeyOk keys := fun b hb => by
  obtain ⟨e, h⟩ := encryptBlockFixed_eq nr keys hn h1 hk b hb
  rw [e]; exact h

theorem counter_block (nonce : List Nat) (hn : nonce.length = 12) (ho : Octets nonce) (c : Nat) :
    Block (nonce ++ ofNat 4 c) := by
  refine ⟨by simp [hn, ofNat_length], fun x hx => ?_⟩
  rcases List.mem_append.mp hx with h | h
  · exact ho x h
  · exact ofNat_octets 4 c x h

theorem counterBlock_eq (nonce : List Nat) (c : Nat) : counterBlock nonce c = nonce ++ ofNat 4 c := by
  rw [counterBlock, wordBytes_eq]

/-- Counter mode with the counter field starting at `c`, octet by octet. -/
def ctrMap (E : List Nat → List Nat) (nonce : List Nat) (c : Nat) (X : List Nat) : List Nat :=
  (List.range X.length).map fun o => X.getD o 0 ^^^ (E (nonce ++ ofNat 4 (c + o / 16))).getD (o % 16) 0

theorem inc32_ofNat (iv : List Nat) (hl : iv.length = 12) (c : Nat) :
    inc32 (iv ++ ofNat 4 c) = iv ++ ofNat 4 (c + 1) := by
  have e1 : (iv ++ ofNat 4 c).take 12 = iv := by rw [← hl, List.take_left]
  have e2 : (iv ++ ofNat 4 c).drop 12 = ofNat 4 c := by rw [← hl, List.drop_left]
  rw [inc32, e1, e2, toNat_ofNat]
  congr 1
  rw [← ofNat_mod 4 (c + 1), ← ofNat_mod 4 ((c % 256 ^ 4 + 1) % 2 ^ 32)]
  congr 1
  rw [show (256 : Nat) ^ 4 = 2 ^ 32 from rfl, Nat.mod_mod]
  omega

theorem gctrBlocks_eq (E : List Nat → List Nat) (iv : List Nat) (hl : iv.length = 12)
    (hE : ∀ c, (E (iv ++ ofNat 4 c)).length = 16) :
    ∀ n c (X : List Nat), X.length ≤ 16 * n → gctrBlocks E n (iv ++ ofNat 4 c) X = ctrMap E iv c X
  | 0, c, X, h => by
    rw [List.length_eq_zero_iff.mp (by omega : X.length = 0)]; rfl
  | n + 1, c, X, h => by
    rw [gctrBlocks, inc32_ofNat iv hl, gctrBlocks_eq E iv hl hE n (c + 1) (X.drop 16) (by simp; omega)]
    have hc := hE c
    apply List.ext_getElem?
    intro o
    simp only [ctrMap, List.getElem?_map, List.length_drop]
    by_cases ho : o < X.length
    · rw [List.getElem?_range ho]
      by_cases h16 : o < 16
      · rw [List.getElem?_append_left (by simp [hc]; omega), List.getElem?_zipWith, List.getElem?_take,
          if_pos h16, List.getElem?_eq_getElem ho, List.getElem?_eq_getElem (show o < (E (iv ++ ofNat 4 c)).length by omega)]
        simp only [Option.map_some, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ho,
          Nat.div_eq_of_lt h16, Nat.mod_eq_of_lt h16, Nat.add_zero,
          List.getElem?_eq_getElem (show o < (E (iv ++ ofNat 4 c)).length by omega), Option.getD_some]
      · have hlen : (List.zipWith (· ^^^ ·) (X.take 16) (E (iv ++ ofNat 4 c))).length = 16 := by
          simp [hc]; omega
        rw [List.getElem?_append_right (by omega), hlen, List.getElem?_map, List.getElem?_range (by omega)]
        simp only [Option.map_some, List.getD_eq_getElem?_getD, List.getElem?_drop]
        have e1 : 16 + (o - 16) = o := by omega
        have e2 : c + 1 + (o - 16) / 16 = c + o / 16 := by omega
        have e3 : (o - 16) % 16 = o % 16 := by omega
        simp only [e1, e2, e3]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
      rfl

/-- GCTR as octets: `GCTR_K(inc_32(J_0), X)` with the counter field from 2. -/
theorem gctr_eq (E : List Nat → List Nat) (iv : List Nat) (hl : iv.length = 12)
    (hE : ∀ c, (E (iv ++ ofNat 4 c)).length = 16) (X : List Nat) :
    gctr E (inc32 (j0 iv)) X = ctrMap E iv 2 X := by
  rw [gctr, j0, inc32_ofNat iv hl]
  exact gctrBlocks_eq E iv hl hE _ 2 X (by omega)

theorem ct_run (key : List (List Nat)) (nonce data : List Nat) :
    ∀ fuel k mask, k ≤ data.length → data.length - k ≤ fuel →
      (0 < k → mask = encryptBlockFixed key (counterBlock nonce (2 + (k - 1) / 16))) →
      (loopWhile (fun st => decide (st.1.length < data.length)) (ctStep key nonce data) fuel
        ((ctrMap (encryptBlockFixed key) nonce 2 data).take k, mask)).1 = ctrMap (encryptBlockFixed key) nonce 2 data
  | 0, k, mask, h1, h2, _ => by
    simp only [loopWhile, show k = data.length by omega]
    exact List.take_of_length_le (by simp [ctrMap])
  | fuel + 1, k, mask, h1, h2, hm => by
    have hlen : ((ctrMap (encryptBlockFixed key) nonce 2 data).take k).length = k := by simp [ctrMap]; omega
    simp only [loopWhile, hlen]
    by_cases hk : k < data.length
    · rw [if_pos (by simpa using hk)]
      have e : ctStep key nonce data ((ctrMap (encryptBlockFixed key) nonce 2 data).take k, mask) =
          ((ctrMap (encryptBlockFixed key) nonce 2 data).take (k + 1),
            encryptBlockFixed key (counterBlock nonce (2 + k / 16))) := by
        have h15 : k &&& 15 = k % 16 := mask_eq_mod k 4
        have h4 : k >>> 4 = k / 16 := shr_eq_div k 4
        simp only [ctStep, hlen, h15, h4]
        have hmask : (if k % 16 = 0 then encryptBlockFixed key (counterBlock nonce (2 + k / 16)) else mask) =
            encryptBlockFixed key (counterBlock nonce (2 + k / 16)) := by
          split
          · rfl
          · rw [hm (by omega)]; congr 3; omega
        rw [hmask]
        congr 1
        rw [List.take_succ, List.getElem?_eq_getElem (by simp [ctrMap]; omega)]
        simp only [ctrMap, List.getElem_map, List.getElem_range, Option.toList_some, at1, octetAt,
          counterBlock_eq, Nat.add_sub_cancel]
      rw [e]
      exact ct_run key nonce data fuel (k + 1) _ (by omega) (by omega) (fun _ => by congr 3)
    · rw [if_neg (by simpa using hk), show k = data.length by omega]
      exact List.take_of_length_le (by simp [ctrMap])

/-- `counter_transform` is counter mode from counter 2, octet by octet. -/
theorem counterTransform_map (key : List (List Nat)) (nonce data : List Nat) :
    counterTransform key nonce data = ctrMap (encryptBlockFixed key) nonce 2 data := by
  have := ct_run key nonce data data.length 0 [] (by omega) (by omega) (by omega)
  simpa [counterTransform] using this

/-- `counter_transform` is `GCTR_K(inc_32(J_0), data)` (SP 800-38D §6.5, §7.1 step 3). -/
theorem counterTransform_eq (key : List (List Nat)) (hk : KeyOk key) (nonce : List Nat) (hl : nonce.length = 12)
    (ho : Octets nonce) (data : List Nat) :
    counterTransform key nonce data = gctr (encryptBlockFixed key) (inc32 (j0 nonce)) data := by
  rw [counterTransform_map, gctr_eq _ nonce hl (fun c => (hk _ (counter_block nonce hl ho c)).1)]

theorem ctrMap_length (E : List Nat → List Nat) (nonce : List Nat) (c : Nat) (X : List Nat) :
    (ctrMap E nonce c X).length = X.length := by simp [ctrMap]

theorem ctrMap_octets (E : List Nat → List Nat) (nonce : List Nat) (c : Nat) (X : List Nat) (hX : Octets X)
    (hE : ∀ c, Octets (E (nonce ++ ofNat 4 c))) : Octets (ctrMap E nonce c X) := by
  intro x hx
  simp only [ctrMap, List.mem_map] at hx
  obtain ⟨o, _, rfl⟩ := hx
  exact xor_lt (getD_lt hX o) (getD_lt (hE _) _)

theorem ctrMap_ctrMap (E : List Nat → List Nat) (nonce : List Nat) (c : Nat) (X : List Nat) :
    ctrMap E nonce c (ctrMap E nonce c X) = X := by
  apply List.ext_getElem (by simp [ctrMap])
  intro o h1 h2
  simp only [ctrMap, List.getElem_map, List.getElem_range, List.length_map, List.length_range,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h2, Option.map_some, Option.getD_some,
    List.getElem?_eq_getElem h2]
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

/-! ### `authenticating_tag` is the §7.1 tag -/

theorem zeroBlock_block : Block zeroBlock := ⟨rfl, by intro x hx; simp [zeroBlock] at hx; omega⟩

theorem blockOf_self (b : List Nat) (h : b.length = 16) : blockOf b = b := by
  apply List.ext_getElem (by simp [blockOf, h])
  intro i h1 h2
  simp [blockOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

theorem toNat_halves {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    toNat (ofNat 8 a ++ ofNat 8 b) = a * 2 ^ 64 + b := by
  rw [toNat_append, toNat_ofNat, toNat_ofNat, ofNat_length, show (256 : Nat) ^ 8 = 2 ^ 64 from rfl,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem padded_mod (d : List Nat) : (padded d).length % 16 = 0 := by rw [padded_length]; omega

/-- `authenticating_tag` is the GCM tag `T` of SP 800-38D §7.1 (steps 1, 2, 4–6). -/
theorem authenticatingTag_eq (key : List (List Nat)) (hk : KeyOk key) (nonce : List Nat) (hl : nonce.length = 12)
    (ho : Octets nonce) (aad ct : List Nat) (ha : Octets aad) (hc : Octets ct) (hal : aad.length ≤ maxLength)
    (hcl : ct.length ≤ maxLength) :
    authenticatingTag key nonce aad ct = tag (encryptBlockFixed key) nonce aad ct := by
  have hz : [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = zeroBlock := rfl
  have hHb := hk zeroBlock zeroBlock_block
  simp only [authenticatingTag, hz]
  obtain ⟨hv, hf⟩ := readBlock_val _ hHb.2
  rw [blockOf_self _ hHb.1] at hv
  generalize hH : readBlock (encryptBlockFixed key zeroBlock) = H at hv hf
  obtain ⟨s1v, s1f⟩ := accumulate_eq H ⟨0, 0⟩ hf ⟨Nat.two_pow_pos 64, Nat.two_pow_pos 64⟩ aad ha
  rw [show (⟨0, 0⟩ : GcmBlock).val = 0 from rfl] at s1v
  generalize accumulate H ⟨0, 0⟩ aad = s1 at s1v s1f
  obtain ⟨s2v, s2f⟩ := accumulate_eq H s1 hf s1f ct hc
  generalize accumulate H s1 ct = s2 at s2v s2f
  have lf : GcmBlock.Fits ⟨aad.length * 8, ct.length * 8⟩ := by
    simp only [GcmBlock.Fits, maxLength] at hal hcl ⊢; omega
  obtain ⟨xv, xf⟩ := xorBlock_val s2f lf
  obtain ⟨fv, ff⟩ := multiplyBlock_eq _ _ xf hf
  generalize hF : multiplyBlock (xorBlock s2 ⟨aad.length * 8, ct.length * 8⟩) H = F at fv ff
  have hS : F.val = ghash (toNat (encryptBlockFixed key zeroBlock))
      (aad ++ List.replicate (padLen aad.length) 0 ++ ct ++ List.replicate (padLen ct.length) 0 ++
        ofNat 8 (8 * aad.length) ++ ofNat 8 (8 * ct.length)) := by
    have e : aad ++ List.replicate (padLen aad.length) 0 ++ ct ++ List.replicate (padLen ct.length) 0 ++
        ofNat 8 (8 * aad.length) ++ ofNat 8 (8 * ct.length) =
        padded aad ++ (padded ct ++ (ofNat 8 (8 * aad.length) ++ ofNat 8 (8 * ct.length))) := by
      simp [padded]
    rw [e, ghash_eq_from, ghashFrom_append _ _ _ _ (padded_mod aad), ghashFrom_append _ _ _ _ (padded_mod ct),
      ghashFrom_block _ _ _ (by simp [ofNat_length]), ← hv, ← s1v, ← s2v,
      toNat_halves (by simp only [maxLength] at hal; omega) (by simp only [maxLength] at hcl; omega), fv, xv]
    simp only [GcmBlock.val, Nat.mul_comm 8]
  have tagBytes : wordBytes F.high 8 ++ wordBytes F.low 8 = ofNat 16 F.val := by
    rw [wordBytes_eq, wordBytes_eq, GcmBlock.val, ofNat_halves ff.2]
  have hm := hk _ (counter_block nonce hl ho 1)
  rw [tagBytes, xorBytes_eq _ _ (by simp [counterBlock_eq, hm.1, ofNat_length]), tag, ← hS, counterBlock_eq, gctr, j0,
    ofNat_length]
  simp only [show (16 + 15) / 16 = 1 from rfl, gctrBlocks, List.append_nil,
    List.take_of_length_le (show (ofNat 16 F.val).length ≤ 16 by simp [ofNat_length])]
  rw [List.take_of_length_le (by simp [ofNat_length, hm.1])]

/-! ### `seal` and `open_record` are GCM-AE and GCM-AD -/

/-- The Brava lengths are within the standard's (§5.2.1.1): `seal` takes at
most `2^32 - 16` plaintext octets (standard: `2^39 - 256` bits), and every
list, the associated data included, has at most `2^32` octets (standard:
`2^64 - 1` bits). -/
theorem supported_of (nonce p aad : List Nat) (hn : nonce.length = 12) (hp : p.length ≤ maxLength - 16)
    (ha : aad.length ≤ maxLength) : supported nonce p aad := by
  simp only [supported, maxLength] at *; omega

/-- `seal` is GCM-AE (`C ‖ T`) for a 12-octet nonce and at most
`2^32 - 16` plaintext octets, and `NONE` otherwise. -/
theorem seal_eq (key : List (List Nat)) (hk : KeyOk key) (nonce p aad : List Nat) (ho : Octets nonce)
    (hp : Octets p) (ha : Octets aad) (hal : aad.length ≤ maxLength) :
    gcmSeal key nonce p aad =
      if nonce.length = 12 ∧ p.length ≤ maxLength - 16 then
        some ((encrypt (encryptBlockFixed key) nonce p aad).1 ++ (encrypt (encryptBlockFixed key) nonce p aad).2)
      else none := by
  by_cases h : nonce.length = 12 ∧ p.length ≤ maxLength - 16
  · rw [if_pos h, gcmSeal, if_neg (by omega), sealFixed, encrypt]
    have hE : ∀ c, Octets (encryptBlockFixed key (nonce ++ ofNat 4 c)) :=
      fun c => (hk _ (counter_block nonce h.1 ho c)).2
    rw [authenticatingTag_eq key hk nonce h.1 ho aad _ ha
      (by rw [counterTransform_map]; exact ctrMap_octets _ _ _ _ hp hE) hal
      (by rw [counterTransform_map, ctrMap_length]; simp only [maxLength] at h ⊢; omega),
      counterTransform_eq key hk nonce h.1 ho]
  · rw [if_neg h, gcmSeal, if_pos (by omega)]

/-- `open_record` is GCM-AD on `C = sealed[1 .. n-16]`, `T = sealed[n-15 .. n]`
for a 12-octet nonce and at least 16 octets, and `NONE` otherwise. -/
theorem openRecord_eq (key : List (List Nat)) (hk : KeyOk key) (nonce sealed aad : List Nat) (ho : Octets nonce)
    (hs : Octets sealed) (ha : Octets aad) (hsl : sealed.length ≤ maxLength) (hal : aad.length ≤ maxLength) :
    openRecord key nonce sealed aad =
      if nonce.length = 12 ∧ 16 ≤ sealed.length then
        decrypt (encryptBlockFixed key) nonce (sealed.take (sealed.length - 16)) aad (sealed.drop (sealed.length - 16))
      else none := by
  by_cases h : nonce.length = 12 ∧ 16 ≤ sealed.length
  · have g1 : ¬ (nonce.length ≠ 12 ∨ sealed.length < 16) := by omega
    have g2 : ¬ (nonce.length ≠ 12 ∨ 8 * (sealed.take (sealed.length - 16)).length > 2 ^ 39 - 256 ∨
        8 * aad.length > 2 ^ 64 - 1 ∨ (sealed.drop (sealed.length - 16)).length ≠ 16) := by
      simp only [List.length_take, List.length_drop, maxLength, Nat.reducePow] at hsl hal ⊢; omega
    rw [if_pos h, decrypt, if_neg g2]
    simp only [openRecord, if_neg g1]
    have hd : Octets (sealed.take (sealed.length - 16)) := octets_sub hs (fun x hx => List.mem_of_mem_take hx)
    rw [authenticatingTag_eq key hk nonce h.1 ho aad _ ha hd hal (by simp; omega),
      counterTransform_eq key hk nonce h.1 ho]
    by_cases ht : sealed.drop (sealed.length - 16) = tag (encryptBlockFixed key) nonce aad (sealed.take (sealed.length - 16))
    · rw [if_pos ht, ht, (HmacImpl.constantTimeEqual_iff _ _).mpr rfl]; rfl
    · rw [if_neg ht]
      have : HmacImpl.constantTimeEqual (sealed.drop (sealed.length - 16))
          (tag (encryptBlockFixed key) nonce aad (sealed.take (sealed.length - 16))) = false := by
        cases e : HmacImpl.constantTimeEqual _ _
        · rfl
        · exact absurd ((HmacImpl.constantTimeEqual_iff _ _).mp e) ht
      rw [this]; rfl
  · rw [if_neg h, openRecord, if_pos (by omega)]

/-- A wrong tag is rejected. -/
theorem openRecord_wrong_tag (key : List (List Nat)) (hk : KeyOk key) (nonce sealed aad : List Nat)
    (ho : Octets nonce) (hs : Octets sealed) (ha : Octets aad) (hsl : sealed.length ≤ maxLength)
    (hal : aad.length ≤ maxLength)
    (ht : sealed.drop (sealed.length - 16) ≠ tag (encryptBlockFixed key) nonce aad (sealed.take (sealed.length - 16))) :
    openRecord key nonce sealed aad = none := by
  rw [openRecord_eq key hk nonce sealed aad ho hs ha hsl hal]
  split
  · rename_i h
    have g2 : ¬ (nonce.length ≠ 12 ∨ 8 * (sealed.take (sealed.length - 16)).length > 2 ^ 39 - 256 ∨
        8 * aad.length > 2 ^ 64 - 1 ∨ (sealed.drop (sealed.length - 16)).length ≠ 16) := by
      simp only [List.length_take, List.length_drop, maxLength, Nat.reducePow] at hsl hal ⊢; omega
    rw [decrypt, if_neg g2, if_neg ht]
  · rfl

/-- Opening what `seal` produced, with the same nonce and associated data,
gives back the plaintext. -/
theorem openRecord_seal (key : List (List Nat)) (hk : KeyOk key) (nonce p aad s : List Nat) (ho : Octets nonce)
    (h : gcmSeal key nonce p aad = some s) :
    openRecord key nonce s aad = some p := by
  rw [gcmSeal] at h
  split at h
  · cases h
  · rename_i hg
    cases h
    have hE : ∀ c, Block (encryptBlockFixed key (nonce ++ ofNat 4 c)) :=
      fun c => hk _ (counter_block nonce (by omega) ho c)
    have hcl : (counterTransform key nonce p).length = p.length := by rw [counterTransform_map, ctrMap_length]
    have htl : (authenticatingTag key nonce aad (counterTransform key nonce p)).length = 16 := by
      simp only [authenticatingTag]
      rw [xorBytes_eq _ _ (by rw [wordBytes_eq, wordBytes_eq, counterBlock_eq, (hE 1).1]; simp [ofNat_length])]
      simp [wordBytes_eq, ofNat_length, counterBlock_eq, (hE 1).1]
    rw [openRecord, if_neg (by simp only [sealFixed, List.length_append, htl]; omega)]
    simp only [sealFixed, List.length_append, htl, Nat.add_sub_cancel, List.take_left, List.drop_left]
    rw [(HmacImpl.constantTimeEqual_iff _ _).mpr rfl]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, counterTransform_map, ctrMap_ctrMap]

/-! ### Instantiated with `aes128_key` -/

theorem block_inc32 (cb : List Nat) (h : Block cb) : Block (inc32 cb) := by
  refine ⟨by simp [inc32, h.1, ofNat_length], fun x hx => ?_⟩
  rcases List.mem_append.mp hx with hx | hx
  · exact h.2 x (List.mem_of_mem_take hx)
  · exact ofNat_octets 4 _ x hx

theorem gctrBlocks_congr (E E' : List Nat → List Nat) (hE : ∀ b, Block b → E b = E' b) :
    ∀ n cb (X : List Nat), Block cb → gctrBlocks E n cb X = gctrBlocks E' n cb X
  | 0, _, _, _ => rfl
  | n + 1, cb, X, h => by
    rw [gctrBlocks, gctrBlocks, hE cb h, gctrBlocks_congr E E' hE n _ _ (block_inc32 cb h)]

theorem j0_block (iv : List Nat) (hl : iv.length = 12) (ho : Octets iv) : Block (j0 iv) :=
  counter_block iv hl ho 1

theorem tag_congr (E E' : List Nat → List Nat) (hE : ∀ b, Block b → E b = E' b) (iv aad c : List Nat)
    (hl : iv.length = 12) (ho : Octets iv) : tag E iv aad c = tag E' iv aad c := by
  simp only [tag, gctr, hE zeroBlock zeroBlock_block, gctrBlocks_congr E E' hE _ _ _ (j0_block iv hl ho)]

theorem encrypt_congr (E E' : List Nat → List Nat) (hE : ∀ b, Block b → E b = E' b) (iv p aad : List Nat)
    (hl : iv.length = 12) (ho : Octets iv) : encrypt E iv p aad = encrypt E' iv p aad := by
  simp only [encrypt, gctr, tag_congr E E' hE _ _ _ hl ho,
    gctrBlocks_congr E E' hE _ _ _ (block_inc32 _ (j0_block iv hl ho))]

theorem decrypt_congr (E E' : List Nat → List Nat) (hE : ∀ b, Block b → E b = E' b) (iv c aad t : List Nat)
    (ho : Octets iv) : decrypt E iv c aad t = decrypt E' iv c aad t := by
  unfold decrypt
  split
  · rfl
  · rename_i h
    have hl : iv.length = 12 := by omega
    simp only [gctr, tag_congr E E' hE _ _ _ hl ho,
      gctrBlocks_congr E E' hE _ _ _ (block_inc32 _ (j0_block iv hl ho))]

/-- The round keys from `aes128_key` encrypt every block as FIPS 197 AES-128. -/
theorem aes128_keys (K : List Nat) (hK : Block K) :
    ∃ keys, aes128Key K = some keys ∧ KeyOk keys ∧ ∀ b, Block b → encryptBlockFixed keys b = AesSpec.aes128 K b := by
  obtain ⟨keys, h1, -, h3, h4⟩ := encryptBlock_aes128 K zeroBlock hK zeroBlock_block
  refine ⟨keys, h1, keyOk_of 10 keys h4 (by omega) h3, fun b hb => ?_⟩
  obtain ⟨keys', h1', h2', -, -⟩ := encryptBlock_aes128 K b hK hb
  rw [h1] at h1'
  cases h1'
  simpa [encryptBlock, hb.1] using h2'

/-- AES-128-GCM: `seal` with the round keys of `aes128_key(K)` is GCM-AE
with `CIPH_K` = FIPS 197 AES-128 under `K`. -/
theorem seal_aes128 (K nonce p aad : List Nat) (hK : Block K) (ho : Octets nonce) (hp : Octets p) (ha : Octets aad)
    (hal : aad.length ≤ maxLength) :
    ∃ keys, aes128Key K = some keys ∧
      gcmSeal keys nonce p aad =
        if nonce.length = 12 ∧ p.length ≤ maxLength - 16 then
          some ((encrypt (AesSpec.aes128 K) nonce p aad).1 ++ (encrypt (AesSpec.aes128 K) nonce p aad).2)
        else none := by
  obtain ⟨keys, h1, hk, he⟩ := aes128_keys K hK
  refine ⟨keys, h1, ?_⟩
  rw [seal_eq keys hk nonce p aad ho hp ha hal]
  split
  · rename_i h
    rw [encrypt_congr _ _ he nonce p aad h.1 ho]
  · rfl

/-- AES-128-GCM: `open_record` with the round keys of `aes128_key(K)` is
GCM-AD with `CIPH_K` = FIPS 197 AES-128 under `K`. -/
theorem openRecord_aes128 (K nonce sealed aad : List Nat) (hK : Block K) (ho : Octets nonce) (hs : Octets sealed)
    (ha : Octets aad) (hsl : sealed.length ≤ maxLength) (hal : aad.length ≤ maxLength) :
    ∃ keys, aes128Key K = some keys ∧
      openRecord keys nonce sealed aad =
        if nonce.length = 12 ∧ 16 ≤ sealed.length then
          decrypt (AesSpec.aes128 K) nonce (sealed.take (sealed.length - 16)) aad (sealed.drop (sealed.length - 16))
        else none := by
  obtain ⟨keys, h1, hk, he⟩ := aes128_keys K hK
  refine ⟨keys, h1, ?_⟩
  rw [openRecord_eq keys hk nonce sealed aad ho hs ha hsl hal, decrypt_congr _ _ he _ _ _ _ ho]

/-! ### Axioms -/

/-- info: 'NetCrypto.GcmImpl.multiplyBlock_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms multiplyBlock_eq

/-- info: 'NetCrypto.GcmImpl.accumulate_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms accumulate_eq

/-- info: 'NetCrypto.GcmImpl.counterTransform_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms counterTransform_eq

/-- info: 'NetCrypto.GcmImpl.authenticatingTag_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms authenticatingTag_eq

/-- info: 'NetCrypto.GcmImpl.seal_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms seal_eq

/-- info: 'NetCrypto.GcmImpl.openRecord_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms openRecord_eq

/-- info: 'NetCrypto.GcmImpl.openRecord_wrong_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms openRecord_wrong_tag

/-- info: 'NetCrypto.GcmImpl.openRecord_seal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms openRecord_seal

/-- info: 'NetCrypto.GcmImpl.seal_aes128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms seal_aes128

/-- info: 'NetCrypto.GcmImpl.openRecord_aes128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms openRecord_aes128


end NetCrypto.GcmImpl
