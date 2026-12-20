import NetCrypto.Sha512Spec
import NetCrypto.Sha256Impl

/-!
The Brava SHA-512 (`standard_source/Hash/hash.brava`, `sha_512_bytes`
and its helpers) as a Lean model, and the proof that it computes the
FIPS 180-4 model of `Sha512Spec.lean` for every message of octets whose
bit length fits 64 bits.

Each definition here transcribes one Brava function, as in
`Sha256Impl.lean`; the helpers SHA-512 shares with SHA-256
(`padded_byte`, `byte_at`, `word_at`, `low_byte`, `low_byte_word`) are the
`Sha256Impl` models. `tools/check_sha512.py` pins the Brava statements and
proves the translated expressions equal to these definitions.

`add_64` calls the intrinsic `add_with_carry(a, b, 0)`. Its model is
`addWithCarry`: the sum modulo `2^64` and the carry `(a + b + c) / 2^64`
(R-17-BITS-3). This library model is read once; it is not proved from the
compiler.

Main theorem: `sha512Bytes_eq`.
-/
namespace NetCrypto.Sha512Impl
open NetCrypto.Sha512Spec NetCrypto.WordLemmas
open NetCrypto.Sha256Impl (lowByte at1 paddedByte lowByte_eq foldl_append_map foldl_congr_inv foldl_rel)

/-! ### The Brava functions -/

/-- The intrinsic `add_with_carry(a, b, c)`: the sum modulo `2^64` beside its carry. -/
def addWithCarry (a b c : Nat) : Nat × Nat := ((a + b + c) % 2 ^ 64, (a + b + c) / 2 ^ 64)

/-- `add_64`. -/
def add64 (a b : Nat) : Nat :=
  let r := addWithCarry a b 0
  if r.2 > 1 then 0 else r.1

/-- `rotr_64`. -/
def rotr64 (x n : Nat) : Nat :=
  (x >>> n) ||| ((x &&& (0xFFFFFFFFFFFFFFFF >>> (64 - n))) <<< (64 - n))

/-- `word_64_at`. -/
def word64At (data : List Nat) (n total bitCount first : Nat) : Nat :=
  paddedByte data n total bitCount first * 72057594037927936 +
    paddedByte data n total bitCount (first + 1) * 281474976710656 +
    paddedByte data n total bitCount (first + 2) * 1099511627776 +
    paddedByte data n total bitCount (first + 3) * 4294967296 +
    paddedByte data n total bitCount (first + 4) * 16777216 +
    paddedByte data n total bitCount (first + 5) * 65536 +
    paddedByte data n total bitCount (first + 6) * 256 +
    paddedByte data n total bitCount (first + 7)

/-- `words_64_bytes`. -/
def words64Bytes (ws : List Nat) : List Nat :=
  ws.foldl (fun out w => out ++ [lowByte (w >>> 56)] ++ [lowByte (w >>> 48)] ++ [lowByte (w >>> 40)] ++
    [lowByte (w >>> 32)] ++ [lowByte (w >>> 24)] ++ [lowByte (w >>> 16)] ++ [lowByte (w >>> 8)] ++
    [lowByte w]) []

/-- `k_512`. -/
def k512 : List Nat := K

/-- The first loop of a block: sixteen big-endian words. -/
def scheduleInit (data : List Nat) (n total bitCount blk : Nat) : List Nat :=
  (List.range' 1 16).foldl
    (fun s t => s ++ [word64At data n total bitCount ((blk - 1) * 128 + (t - 1) * 8 + 1)]) []

def sigma0I (x15 : Nat) : Nat := rotr64 x15 1 ^^^ rotr64 x15 8 ^^^ (x15 >>> 7)
def sigma1I (x2 : Nat) : Nat := rotr64 x2 19 ^^^ rotr64 x2 61 ^^^ (x2 >>> 6)

/-- The second loop of a block, step `t`. -/
def scheduleStep (s : List Nat) (t : Nat) : List Nat :=
  s ++ [add64 (add64 (at1 s (t - 16)) (sigma0I (at1 s (t - 15))))
              (add64 (at1 s (t - 7)) (sigma1I (at1 s (t - 2))))]

def bigS1I (e : Nat) : Nat := rotr64 e 14 ^^^ rotr64 e 18 ^^^ rotr64 e 41
def bigS0I (a : Nat) : Nat := rotr64 a 28 ^^^ rotr64 a 34 ^^^ rotr64 a 39
def choiceI (e f g : Nat) : Nat := (e &&& f) ^^^ ((e ^^^ 0xFFFFFFFFFFFFFFFF) &&& g)
def majorityI (a b c : Nat) : Nat := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
def temp1I (k s : List Nat) (v : Vars) (t : Nat) : Nat :=
  add64 (add64 (add64 v.h (bigS1I v.e)) (add64 (choiceI v.e v.f v.g) (at1 k t))) (at1 s t)

/-- The third loop of a block, round `t`: `vh = vg`, …, `va = temp1 + temp2`. -/
def roundI (k s : List Nat) (v : Vars) (t : Nat) : Vars :=
  let temp1 := temp1I k s v t
  let temp2 := add64 (bigS0I v.a) (majorityI v.a v.b v.c)
  ⟨add64 temp1 temp2, v.a, v.b, v.c, add64 v.d temp1, v.e, v.f, v.g⟩

/-- One iteration of `for blk in 1..block_count`. -/
def blockStep (data : List Nat) (n total bitCount : Nat) (h : Vars) (blk : Nat) : Vars :=
  let s := (List.range' 17 64).foldl scheduleStep (scheduleInit data n total bitCount blk)
  let v := (List.range' 1 80).foldl (roundI k512 s) h
  ⟨add64 h.a v.a, add64 h.b v.b, add64 h.c v.c, add64 h.d v.d,
   add64 h.e v.e, add64 h.f v.f, add64 h.g v.g, add64 h.h v.h⟩

def initial : Vars :=
  ⟨0x6A09E667F3BCC908, 0xBB67AE8584CAA73B, 0x3C6EF372FE94F82B, 0xA54FF53A5F1D36F1,
   0x510E527FADE682D1, 0x9B05688C2B3E6C1F, 0x1F83D9ABFB41BD6B, 0x5BE0CD19137E2179⟩

/-- `sha_512_bytes`. -/
def sha512Bytes (data : List Nat) : List Nat :=
  let n := data.length
  let bitCount := n * 8
  let blockCount := (n + 144) >>> 7
  let total := blockCount * 128
  let h := (List.range' 1 blockCount).foldl (blockStep data n total bitCount) initial
  words64Bytes [h.a, h.b, h.c, h.d, h.e, h.f, h.g, h.h]

/-! ### Word operations equal the FIPS operations -/

theorem add_lt (a b : Nat) : add a b < 2 ^ 64 := Nat.mod_lt _ (by decide)

theorem add64_eq {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : add64 a b = add a b := by
  unfold add64 addWithCarry add
  have h : ¬ ((a + b) / 2 ^ 64 > 1) := by simp only [Nat.reducePow] at *; omega
  simp [h]

theorem rotr64_eq {x : Nat} (hx : x < 2 ^ 64) {n : Nat} (hn : n ≤ 64) : rotr64 x n = rotr n x := by
  have e : (0xFFFFFFFFFFFFFFFF : Nat) = 2 ^ 64 - 1 := rfl
  simp only [rotr64, rotr, e, ones_shr hn, mask_eq_mod, low_bits_shl hn]

theorem rotr_lt {x : Nat} (hx : x < 2 ^ 64) (n : Nat) : rotr n x < 2 ^ 64 := by
  unfold rotr
  apply Nat.or_lt_two_pow _ (mod_lt_pow _ _)
  rw [shr_eq_div]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx

theorem shr_lt' {x : Nat} (hx : x < 2 ^ 64) (n : Nat) : x >>> n < 2 ^ 64 := by
  rw [shr_eq_div]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx

theorem complement_eq {x : Nat} (hx : x < 2 ^ 64) : x ^^^ 0xFFFFFFFFFFFFFFFF = complement x :=
  xor_ones (n := 64) hx

theorem sigma0I_eq {x : Nat} (hx : x < 2 ^ 64) : sigma0I x = smallSigma0 x := by
  simp only [sigma0I, smallSigma0, shr, rotr64_eq hx (by decide : 1 ≤ 64), rotr64_eq hx (by decide : 8 ≤ 64)]

theorem sigma1I_eq {x : Nat} (hx : x < 2 ^ 64) : sigma1I x = smallSigma1 x := by
  simp only [sigma1I, smallSigma1, shr, rotr64_eq hx (by decide : 19 ≤ 64), rotr64_eq hx (by decide : 61 ≤ 64)]

theorem smallSigma0_lt {x : Nat} (hx : x < 2 ^ 64) : smallSigma0 x < 2 ^ 64 :=
  Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (rotr_lt hx _) (rotr_lt hx _)) (shr_lt' hx _)

theorem smallSigma1_lt {x : Nat} (hx : x < 2 ^ 64) : smallSigma1 x < 2 ^ 64 :=
  Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (rotr_lt hx _) (rotr_lt hx _)) (shr_lt' hx _)

theorem bigSigma0_lt {x : Nat} (hx : x < 2 ^ 64) : bigSigma0 x < 2 ^ 64 :=
  Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (rotr_lt hx _) (rotr_lt hx _)) (rotr_lt hx _)

theorem bigSigma1_lt {x : Nat} (hx : x < 2 ^ 64) : bigSigma1 x < 2 ^ 64 :=
  Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (rotr_lt hx _) (rotr_lt hx _)) (rotr_lt hx _)

theorem ch_lt (x : Nat) {y z : Nat} (hy : y < 2 ^ 64) (hz : z < 2 ^ 64) : ch x y z < 2 ^ 64 :=
  Nat.xor_lt_two_pow (Nat.and_lt_two_pow _ hy) (Nat.and_lt_two_pow _ hz)

theorem maj_lt (x : Nat) {y z : Nat} (hy : y < 2 ^ 64) (hz : z < 2 ^ 64) : maj x y z < 2 ^ 64 :=
  Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (Nat.and_lt_two_pow _ hy) (Nat.and_lt_two_pow _ hz))
    (Nat.and_lt_two_pow _ hz)

/-! ### Padding: `padded_byte` reads the FIPS padded message -/

theorem pad_length (data : List Nat) :
    (pad data).length = ((data.length + 144) >>> 7) * 128 := by
  simp only [pad, List.length_append, List.length_replicate, lengthOctets, List.length_map,
    List.length_cons, List.length_nil, zeroOctets, shr_eq_div]
  omega

theorem getD_lengthOctets (l j : Nat) (hj : j < 16) :
    (lengthOctets l).getD j 0 = lowByte (l >>> (120 - 8 * j)) := by
  rw [lowByte_eq]
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
      j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15) with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> rfl

/-- Octet `i` (0-based) of the padded message. -/
theorem pad_getD (data : List Nat) (i : Nat) :
    (pad data).getD i 0 =
      if i < data.length then data.getD i 0
      else if i = data.length then 128
      else if i < data.length + 1 + zeroOctets data.length then 0
      else (lengthOctets (8 * data.length)).getD (i - (data.length + 1 + zeroOctets data.length)) 0 := by
  simp only [pad, List.getD_eq_getElem?_getD]
  by_cases a : i < data.length
  · rw [if_pos a, List.getElem?_append_left (by first | omega | (simp; omega)), List.getElem?_append_left (by first | omega | (simp; omega)),
      List.getElem?_append_left (by first | omega | (simp; omega))]
  rw [if_neg a]
  by_cases b : i = data.length
  · subst b
    rw [if_pos rfl, List.getElem?_append_left (by simp), List.getElem?_append_left (by simp),
      List.getElem?_append_right (Nat.le_refl _)]
    simp
  rw [if_neg b]
  by_cases c : i < data.length + 1 + zeroOctets data.length
  · rw [if_pos c, List.getElem?_append_left (by first | omega | (simp; omega)), List.getElem?_append_right (by first | omega | (simp; omega)),
      List.getElem?_replicate]
    simp only [List.length_append, List.length_singleton]
    rw [if_pos (by omega)]; rfl
  · rw [if_neg c, List.getElem?_append_right (by first | omega | (simp; omega))]
    simp only [List.length_append, List.length_singleton, List.length_replicate]

/-- The upper eight octets of the 128-bit length field are zero: Brava's
`padded_byte` writes only the low eight, which suffices while the bit
length fits 64 bits. -/
theorem high_length_octet {l : Nat} (hl : l < 2 ^ 64) (s : Nat) (hs : 64 ≤ s) : lowByte (l >>> s) = 0 := by
  rw [lowByte_eq, shr_eq_div, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hl (Nat.pow_le_pow_right (by decide) hs))]

theorem paddedByte_eq (data : List Nat) (hl : data.length * 8 < 2 ^ 64) (p : Nat) (h1 : 1 ≤ p)
    (h2 : p ≤ ((data.length + 144) >>> 7) * 128) :
    paddedByte data data.length (((data.length + 144) >>> 7) * 128) (data.length * 8) p =
      (pad data).getD (p - 1) 0 := by
  have hz : ((data.length + 144) >>> 7) * 128 = data.length + 17 + zeroOctets data.length := by
    simp only [zeroOctets, shr_eq_div]; omega
  have big := high_length_octet hl
  generalize ((data.length + 144) >>> 7) * 128 = total at hz h2 ⊢
  rw [pad_getD]
  unfold paddedByte
  by_cases a : p ≤ data.length
  · rw [if_pos a, if_pos (show p - 1 < data.length by omega), at1]
  rw [if_neg a, if_neg (show ¬ p - 1 < data.length by omega)]
  by_cases b : p = data.length + 1
  · rw [if_pos b, if_pos (show p - 1 = data.length by omega)]
  rw [if_neg b, if_neg (show ¬ p - 1 = data.length by omega)]
  by_cases c : p - 1 < data.length + 1 + zeroOctets data.length
  · rw [if_pos c]
    repeat rw [if_neg (show ¬ (_ = total) by omega)]
  rw [if_neg c]
  obtain ⟨j, hj⟩ : ∃ j, total = p + j := ⟨total - p, by omega⟩
  have j16 : j < 16 := by omega
  have e : p - 1 - (data.length + 1 + zeroOctets data.length) = 15 - j := by omega
  rw [e, getD_lengthOctets _ _ (by omega), (by omega : 120 - 8 * (15 - j) = 8 * j), Nat.mul_comm 8]
  subst hj
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
      j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15) with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
    simp [big _ (by decide : 64 ≤ 64), big _ (by decide : 64 ≤ 72), big _ (by decide : 64 ≤ 80),
      big _ (by decide : 64 ≤ 88), big _ (by decide : 64 ≤ 96), big _ (by decide : 64 ≤ 104),
      big _ (by decide : 64 ≤ 112), big _ (by decide : 64 ≤ 120)]

/-! ### Parsing: the first sixteen schedule words are the block's words -/

/-- Word `i` of the 128-octet block at octet `base` of `P`. -/
def blockWords (P : List Nat) (base : Nat) : List Nat :=
  (List.range 16).map fun i =>
    word (P.getD (base + 8 * i) 0) (P.getD (base + 8 * i + 1) 0) (P.getD (base + 8 * i + 2) 0)
      (P.getD (base + 8 * i + 3) 0) (P.getD (base + 8 * i + 4) 0) (P.getD (base + 8 * i + 5) 0)
      (P.getD (base + 8 * i + 6) 0) (P.getD (base + 8 * i + 7) 0)

theorem words_eq : ∀ (xs : List Nat), words xs =
    (List.range (xs.length / 8)).map fun i =>
      word (xs.getD (8 * i) 0) (xs.getD (8 * i + 1) 0) (xs.getD (8 * i + 2) 0) (xs.getD (8 * i + 3) 0)
        (xs.getD (8 * i + 4) 0) (xs.getD (8 * i + 5) 0) (xs.getD (8 * i + 6) 0) (xs.getD (8 * i + 7) 0)
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest => by
    rw [words, words_eq rest]
    have e : (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest).length / 8 = rest.length / 8 + 1 := by
      simp; omega
    rw [e, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map]
    congr 1
  | [] => by simp [words]
  | [_] => by simp [words]
  | [_, _] => by simp [words]
  | [_, _, _] => by simp [words]
  | [_, _, _, _] => by simp [words]
  | [_, _, _, _, _] => by simp [words]
  | [_, _, _, _, _, _] => by simp [words]
  | [_, _, _, _, _, _, _] => by simp [words]

theorem blocks_eq : ∀ (k : Nat) (P : List Nat),
    blocks k P = (List.range k).map fun i => (P.drop (128 * i)).take 128
  | 0, _ => rfl
  | k + 1, P => by
    rw [blocks, blocks_eq k, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, Nat.mul_zero, List.drop_zero]
    congr 1
    apply List.map_congr_left
    intro i _
    simp only [Function.comp, List.drop_drop]
    congr 2; omega

theorem words_block (P : List Nat) (base : Nat) (h : base + 128 ≤ P.length) :
    words ((P.drop base).take 128) = blockWords P base := by
  rw [words_eq, blockWords]
  have l : ((P.drop base).take 128).length / 8 = 16 := by simp; omega
  rw [l]
  apply List.map_congr_left
  intro i hi
  have hi : i < 16 := List.mem_range.mp hi
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop]
  rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega),
    if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega)]
  simp only [Nat.add_assoc]

theorem scheduleInit_eq (data : List Nat) (hl : data.length * 8 < 2 ^ 64) (blk : Nat) (h1 : 1 ≤ blk)
    (h2 : blk ≤ (data.length + 144) >>> 7) :
    scheduleInit data data.length (((data.length + 144) >>> 7) * 128) (data.length * 8) blk =
      blockWords (pad data) ((blk - 1) * 128) := by
  rw [scheduleInit, foldl_append_map, List.nil_append, blockWords, List.range'_eq_map_range,
    List.map_map]
  apply List.map_congr_left
  intro i hi
  have hi : i < 16 := List.mem_range.mp hi
  simp only [Function.comp, word64At, word]
  have q : ∀ j, j < 8 → paddedByte data data.length (((data.length + 144) >>> 7) * 128) (data.length * 8)
      ((blk - 1) * 128 + (1 + i - 1) * 8 + 1 + j) = (pad data).getD ((blk - 1) * 128 + 8 * i + j) 0 := by
    intro j hj
    rw [paddedByte_eq data hl _ (by omega) (by simp only [shr_eq_div] at h2 ⊢; omega)]
    congr 1; omega
  have q0 := q 0 (by decide)
  simp only [Nat.add_zero] at q0
  rw [q0, q 1 (by decide), q 2 (by decide), q 3 (by decide), q 4 (by decide), q 5 (by decide),
    q 6 (by decide), q 7 (by decide)]

/-! ### The schedule extension -/

def Bounded (s : List Nat) : Prop := ∀ w ∈ s, w < 2 ^ 64

theorem at1_lt {s : List Nat} (h : Bounded s) (k : Nat) : at1 s k < 2 ^ 64 := by
  unfold at1
  rw [List.getD_eq_getElem?_getD]
  cases e : s[k - 1]? with
  | none => simp
  | some w => exact h w (List.mem_of_getElem? e)

theorem scheduleStep_eq (s : List Nat) (t : Nat) (hb : Bounded s) (ht : s.length + 1 = t) (h17 : 17 ≤ t) :
    scheduleStep s t = extend s := by
  have b := at1_lt hb
  simp only [scheduleStep, extend, sigma0I_eq (b _), sigma1I_eq (b _),
    add64_eq (b _) (smallSigma0_lt (b _)), add64_eq (b _) (smallSigma1_lt (b _)),
    add64_eq (add_lt _ _) (add_lt _ _)]
  unfold at1
  rw [(by omega : t - 16 - 1 = s.length - 16), (by omega : t - 15 - 1 = s.length - 15),
    (by omega : t - 7 - 1 = s.length - 7), (by omega : t - 2 - 1 = s.length - 2)]
  congr 2
  simp only [add]; omega

theorem extend_bounded {s : List Nat} (h : Bounded s) : Bounded (extend s) := by
  intro w hw
  simp only [extend, List.mem_append, List.mem_singleton] at hw
  rcases hw with hw | hw
  · exact h w hw
  · subst hw; exact add_lt _ _

theorem extend_length (s : List Nat) : (extend s).length = s.length + 1 := by simp [extend]

theorem schedule_loop : ∀ (k : Nat) (s : List Nat) (start : Nat), Bounded s → s.length + 1 = start →
    17 ≤ start → (List.range' start k).foldl scheduleStep s = extendTimes k s
  | 0, _, _, _, _, _ => rfl
  | k + 1, s, start, hb, hl, h17 => by
    rw [List.range'_succ, List.foldl_cons, scheduleStep_eq s start hb hl h17, extendTimes]
    exact schedule_loop k (extend s) (start + 1) (extend_bounded hb) (by rw [extend_length]; omega)
      (by omega)

theorem schedule_bounded : ∀ (k : Nat) (s : List Nat), Bounded s → Bounded (extendTimes k s)
  | 0, _, h => h
  | k + 1, s, h => schedule_bounded k (extend s) (extend_bounded h)

theorem word_lt {b0 b1 b2 b3 b4 b5 b6 b7 : Nat} (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256)
    (h3 : b3 < 256) (h4 : b4 < 256) (h5 : b5 < 256) (h6 : b6 < 256) (h7 : b7 < 256) :
    word b0 b1 b2 b3 b4 b5 b6 b7 < 2 ^ 64 := by
  simp only [word, Nat.reducePow]; omega

theorem pad_octets (data : List Nat) (hd : ∀ b ∈ data, b < 256) : ∀ b ∈ pad data, b < 256 := by
  intro b hb
  simp only [pad, List.mem_append] at hb
  rcases hb with ((hb | hb) | hb) | hb
  · exact hd b hb
  · simp at hb; omega
  · simp [List.mem_replicate] at hb; omega
  · simp only [lengthOctets, List.mem_map] at hb
    obtain ⟨s, _, hb⟩ := hb
    rw [← hb]; exact Nat.mod_lt _ (by decide)

theorem getD_octet {P : List Nat} (h : ∀ b ∈ P, b < 256) (i : Nat) : P.getD i 0 < 256 := by
  rw [List.getD_eq_getElem?_getD]
  cases e : P[i]? with
  | none => simp
  | some w => exact h w (List.mem_of_getElem? e)

theorem blockWords_bounded {P : List Nat} (h : ∀ b ∈ P, b < 256) (base : Nat) :
    Bounded (blockWords P base) := by
  intro w hw
  simp only [blockWords, List.mem_map] at hw
  obtain ⟨i, _, rfl⟩ := hw
  exact word_lt (getD_octet h _) (getD_octet h _) (getD_octet h _) (getD_octet h _)
    (getD_octet h _) (getD_octet h _) (getD_octet h _) (getD_octet h _)

/-! ### Rounds -/

def VarsBounded (v : Vars) : Prop :=
  v.a < 2 ^ 64 ∧ v.b < 2 ^ 64 ∧ v.c < 2 ^ 64 ∧ v.d < 2 ^ 64 ∧
    v.e < 2 ^ 64 ∧ v.f < 2 ^ 64 ∧ v.g < 2 ^ 64 ∧ v.h < 2 ^ 64

theorem K_bounded : Bounded K := by unfold Bounded; decide

theorem roundI_eq (k s : List Nat) (v : Vars) (t : Nat) (hv : VarsBounded v) (hk : Bounded k)
    (hs : Bounded s) :
    roundI k s v t = round v (at1 k t) (at1 s t) := by
  obtain ⟨ha, hb, hc, hd, he, hf, hg, hh⟩ := hv
  have S1 : bigS1I v.e = bigSigma1 v.e := by
    simp only [bigS1I, bigSigma1, rotr64_eq he (by decide : 14 ≤ 64), rotr64_eq he (by decide : 18 ≤ 64),
      rotr64_eq he (by decide : 41 ≤ 64)]
  have S0 : bigS0I v.a = bigSigma0 v.a := by
    simp only [bigS0I, bigSigma0, rotr64_eq ha (by decide : 28 ≤ 64), rotr64_eq ha (by decide : 34 ≤ 64),
      rotr64_eq ha (by decide : 39 ≤ 64)]
  have C : choiceI v.e v.f v.g = ch v.e v.f v.g := by simp only [choiceI, ch, complement_eq he]
  have M : majorityI v.a v.b v.c = maj v.a v.b v.c := rfl
  have bk := at1_lt hk t
  have bs := at1_lt hs t
  have b1 := bigSigma1_lt he
  have b0 := bigSigma0_lt ha
  have bc := ch_lt v.e hf hg
  have bm := maj_lt v.a hb hc
  simp only [roundI, round, temp1I, S1, S0, C, M, add64_eq hh b1, add64_eq bc bk,
    add64_eq (add_lt _ _) (add_lt _ _), add64_eq (add_lt _ _) bs, add64_eq b0 bm,
    add64_eq hd (add_lt _ _)]
  congr 1 <;> simp only [add] <;> omega

theorem round_bounded (v : Vars) (k w : Nat) (hv : VarsBounded v) : VarsBounded (round v k w) := by
  obtain ⟨ha, hb, hc, hd, he, hf, hg, hh⟩ := hv
  exact ⟨add_lt _ _, ha, hb, hc, add_lt _ _, he, hf, hg⟩

theorem rounds_eq (s : List Nat) (hs : Bounded s) (v : Vars) (hv : VarsBounded v) :
    (List.range' 1 80).foldl (roundI k512 s) v = rounds s v := by
  rw [List.range'_eq_map_range, List.foldl_map, rounds]
  apply foldl_congr_inv VarsBounded _ _ (fun b a hb => round_bounded b _ _ hb) _ _ _ hv
  intro b t hb
  rw [roundI_eq _ _ _ _ hb (show Bounded k512 from K_bounded) hs]
  simp only [at1, Nat.add_sub_cancel_left, k512]

theorem rounds_bounded (s : List Nat) (v : Vars) (hv : VarsBounded v) : VarsBounded (rounds s v) := by
  unfold rounds
  generalize List.range 80 = l
  induction l generalizing v with
  | nil => exact hv
  | cons t l ih => exact ih _ (round_bounded _ _ _ hv)

/-! ### Blocks -/

theorem ofList_toList (v : Vars) : Vars.ofList v.toList = v := rfl

theorem blockStep_eq (data : List Nat) (hd : ∀ b ∈ data, b < 256) (hl : data.length * 8 < 2 ^ 64)
    (h : Vars) (hv : VarsBounded h)
    (blk : Nat) (h1 : 1 ≤ blk) (h2 : blk ≤ (data.length + 144) >>> 7) :
    (blockStep data data.length (((data.length + 144) >>> 7) * 128) (data.length * 8) h blk).toList =
      compress h.toList (((pad data).drop (128 * (blk - 1))).take 128) ∧
    VarsBounded (blockStep data data.length (((data.length + 144) >>> 7) * 128) (data.length * 8) h blk) := by
  have hP := pad_octets data hd
  have init := scheduleInit_eq data hl blk h1 h2
  have wb := words_block (pad data) ((blk - 1) * 128)
    (by rw [pad_length]; simp only [shr_eq_div] at h2 ⊢; omega)
  have sched : (List.range' 17 64).foldl scheduleStep
      (scheduleInit data data.length (((data.length + 144) >>> 7) * 128) (data.length * 8) blk) =
      schedule (words (((pad data).drop (128 * (blk - 1))).take 128)) := by
    rw [init, Nat.mul_comm 128, wb, schedule]
    apply schedule_loop 64 _ 17 (blockWords_bounded hP _) _ (by decide)
    simp [blockWords]
  have sb : Bounded (schedule (words (((pad data).drop (128 * (blk - 1))).take 128))) := by
    rw [Nat.mul_comm 128, wb, schedule]
    exact schedule_bounded 64 _ (blockWords_bounded hP _)
  have r := rounds_eq ((List.range' 17 64).foldl scheduleStep
      (scheduleInit data data.length (((data.length + 144) >>> 7) * 128) (data.length * 8) blk))
      (by rw [sched]; exact sb) h hv
  have rb := rounds_bounded ((List.range' 17 64).foldl scheduleStep
      (scheduleInit data data.length (((data.length + 144) >>> 7) * 128) (data.length * 8) blk)) h hv
  rw [sched] at r rb
  obtain ⟨va, vb, vc, vd, ve, vf, vg, vh⟩ := rb
  obtain ⟨ha, hb, hc, hd', he, hf, hg, hh⟩ := hv
  simp only [blockStep, compress, r, sched, ofList_toList, add64_eq ha va, add64_eq hb vb, add64_eq hc vc,
    add64_eq hd' vd, add64_eq he ve, add64_eq hf vf, add64_eq hg vg, add64_eq hh vh]
  constructor
  · simp only [Vars.toList, List.zipWith_cons_cons, List.zipWith_nil_left, add, Nat.add_comm]
  · simp only [VarsBounded]
    exact ⟨add_lt _ _, add_lt _ _, add_lt _ _, add_lt _ _, add_lt _ _, add_lt _ _, add_lt _ _, add_lt _ _⟩

theorem words64Bytes_eq : ∀ (ws : List Nat) (acc : List Nat),
    ws.foldl (fun out w => out ++ [lowByte (w >>> 56)] ++ [lowByte (w >>> 48)] ++ [lowByte (w >>> 40)] ++
      [lowByte (w >>> 32)] ++ [lowByte (w >>> 24)] ++ [lowByte (w >>> 16)] ++ [lowByte (w >>> 8)] ++
      [lowByte w]) acc = acc ++ ws.flatMap wordOctets
  | [], acc => by simp
  | w :: ws, acc => by
    rw [List.foldl_cons, words64Bytes_eq ws]
    simp only [List.flatMap_cons, wordOctets, lowByte_eq,
      List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append,
      Nat.shiftRight_zero]

/-- **The Brava SHA-512 is FIPS 180-4 SHA-512**, for every message of octets
whose bit length fits 64 bits (Brava lists hold at most `2^32` elements,
R-07-COLL-6, so every Brava message qualifies). -/
theorem sha512Bytes_eq (data : List Nat) (hd : ∀ b ∈ data, b < 256) (hl : data.length * 8 < 2 ^ 64) :
    sha512Bytes data = sha512 data := by
  simp only [sha512Bytes, sha512, pad_length, Nat.mul_div_cancel _ (by decide : 0 < 128)]
  rw [blocks_eq, List.foldl_map, List.range'_eq_map_range, List.foldl_map]
  have := foldl_rel (fun (v : Vars) (H : List Nat) => H = v.toList ∧ VarsBounded v)
    (fun v i => blockStep data data.length (((data.length + 144) >>> 7) * 128) (data.length * 8) v (1 + i))
    (fun H i => compress H (((pad data).drop (128 * i)).take 128)) (List.range ((data.length + 144) >>> 7))
    (by
      intro v H i hi ⟨e, hv⟩
      have hi := List.mem_range.mp hi
      obtain ⟨q, b⟩ := blockStep_eq data hd hl v hv (1 + i) (by omega) (by omega)
      rw [Nat.add_sub_cancel_left] at q
      exact ⟨by rw [e, q], b⟩)
    initial H0 ⟨rfl, by unfold VarsBounded initial; decide⟩
  rw [this.1, words64Bytes, words64Bytes_eq, List.nil_append]
  rfl

/-- info: 'NetCrypto.Sha512Impl.sha512Bytes_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sha512Bytes_eq

end NetCrypto.Sha512Impl
