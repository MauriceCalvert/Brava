import NetCrypto.Sha256Spec
import NetCrypto.WordLemmas

/-!
The Brava SHA-256 (`standard_source/Hash/hash.brava`, `sha_256_bytes`
and its helpers) as a Lean model, and the proof that it computes the
FIPS 180-4 model of `Sha256Spec.lean` for every message of octets.

Each definition here transcribes one Brava function; a `for i in a..b`
loop that updates state is a `foldl` over `List.range' a (b - a + 1)`;
Brava's 1-based `get` is `getD (k - 1) 0` (every read is at `k ≥ 1`).
`tools/check_tls_crypto.py` pins the Brava statements and proves the
translated expressions equal to these definitions.

Main theorem: `sha256Bytes_eq`.
-/
namespace NetCrypto.Sha256Impl
open NetCrypto.Sha256Spec NetCrypto.WordLemmas

/-! ### The Brava functions -/

/-- `low_byte`, `low_byte_word`: `bit_and(w, 0xFF)`. -/
def lowByte (w : Nat) : Nat := w &&& 0xFF
/-- `byte_at`, `word_at`: element `k` (1-based), 0 past the end. -/
def at1 (xs : List Nat) (k : Nat) : Nat := xs.getD (k - 1) 0

/-- `padded_byte`. -/
def paddedByte (data : List Nat) (n total bitCount p : Nat) : Nat :=
  if p ≤ n then at1 data p
  else if p = n + 1 then 128
  else if p = total then lowByte bitCount
  else if p + 1 = total then lowByte (bitCount >>> 8)
  else if p + 2 = total then lowByte (bitCount >>> 16)
  else if p + 3 = total then lowByte (bitCount >>> 24)
  else if p + 4 = total then lowByte (bitCount >>> 32)
  else if p + 5 = total then lowByte (bitCount >>> 40)
  else if p + 6 = total then lowByte (bitCount >>> 48)
  else if p + 7 = total then lowByte (bitCount >>> 56)
  else 0

/-- `word_32_at`. -/
def word32At (data : List Nat) (n total bitCount first : Nat) : Nat :=
  paddedByte data n total bitCount first * 16777216 +
    paddedByte data n total bitCount (first + 1) * 65536 +
    paddedByte data n total bitCount (first + 2) * 256 +
    paddedByte data n total bitCount (first + 3)

/-- `words_32_bytes`. -/
def words32Bytes (ws : List Nat) : List Nat :=
  ws.foldl (fun out w => out ++ [lowByte (w >>> 24)] ++ [lowByte (w >>> 16)] ++ [lowByte (w >>> 8)] ++
    [lowByte w]) []

/-- `low_32`. -/
def low32 (w : Nat) : Nat := w &&& 0xFFFFFFFF
/-- `add_32`. -/
def add32 (a b : Nat) : Nat := low32 (low32 a + low32 b)
/-- `rotr_32`. -/
def rotr32 (x n : Nat) : Nat :=
  (low32 x >>> n) ||| ((low32 x &&& (0xFFFFFFFF >>> (32 - n))) <<< (32 - n))

/-- `k_256`. -/
def k256 : List Nat := K

/-- The first loop of a block: sixteen big-endian words. -/
def scheduleInit (data : List Nat) (n total bitCount blk : Nat) : List Nat :=
  (List.range' 1 16).foldl
    (fun s t => s ++ [word32At data n total bitCount ((blk - 1) * 64 + (t - 1) * 4 + 1)]) []

def sigma0I (x15 : Nat) : Nat := rotr32 x15 7 ^^^ rotr32 x15 18 ^^^ (x15 >>> 3)
def sigma1I (x2 : Nat) : Nat := rotr32 x2 17 ^^^ rotr32 x2 19 ^^^ (x2 >>> 10)

/-- The second loop of a block, step `t`. -/
def scheduleStep (s : List Nat) (t : Nat) : List Nat :=
  s ++ [add32 (add32 (at1 s (t - 16)) (sigma0I (at1 s (t - 15))))
              (add32 (at1 s (t - 7)) (sigma1I (at1 s (t - 2))))]

def bigS1I (e : Nat) : Nat := rotr32 e 6 ^^^ rotr32 e 11 ^^^ rotr32 e 25
def bigS0I (a : Nat) : Nat := rotr32 a 2 ^^^ rotr32 a 13 ^^^ rotr32 a 22
def choiceI (e f g : Nat) : Nat := (e &&& f) ^^^ ((e ^^^ 0xFFFFFFFF) &&& g)
def majorityI (a b c : Nat) : Nat := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
def temp1I (k s : List Nat) (v : Vars) (t : Nat) : Nat :=
  add32 (add32 (add32 v.h (bigS1I v.e)) (add32 (choiceI v.e v.f v.g) (at1 k t))) (at1 s t)

/-- The third loop of a block, round `t`: `vh = vg`, …, `va = temp1 + temp2`. -/
def roundI (k s : List Nat) (v : Vars) (t : Nat) : Vars :=
  let temp1 := temp1I k s v t
  let temp2 := add32 (bigS0I v.a) (majorityI v.a v.b v.c)
  ⟨add32 temp1 temp2, v.a, v.b, v.c, add32 v.d temp1, v.e, v.f, v.g⟩

/-- One iteration of `for blk in 1..block_count`. -/
def blockStep (data : List Nat) (n total bitCount : Nat) (h : Vars) (blk : Nat) : Vars :=
  let s := (List.range' 17 48).foldl scheduleStep (scheduleInit data n total bitCount blk)
  let v := (List.range' 1 64).foldl (roundI k256 s) h
  ⟨add32 h.a v.a, add32 h.b v.b, add32 h.c v.c, add32 h.d v.d,
   add32 h.e v.e, add32 h.f v.f, add32 h.g v.g, add32 h.h v.h⟩

def initial : Vars :=
  ⟨0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19⟩

/-- `sha_256_bytes`. -/
def sha256Bytes (data : List Nat) : List Nat :=
  let n := data.length
  let bitCount := n * 8
  let blockCount := (n + 72) >>> 6
  let total := blockCount * 64
  let h := (List.range' 1 blockCount).foldl (blockStep data n total bitCount) initial
  words32Bytes [h.a, h.b, h.c, h.d, h.e, h.f, h.g, h.h]

/-! ### Word operations equal the FIPS operations -/

theorem low32_eq (w : Nat) : low32 w = w % 2 ^ 32 := mask_eq_mod w 32

theorem add32_eq (a b : Nat) : add32 a b = add a b := by
  simp only [add32, low32_eq, add]; omega

theorem rotr32_eq {x : Nat} (hx : x < 2 ^ 32) {n : Nat} (hn : n ≤ 32) : rotr32 x n = rotr n x := by
  have e : (0xFFFFFFFF : Nat) = 2 ^ 32 - 1 := rfl
  have lx : low32 x = x := by rw [low32_eq, Nat.mod_eq_of_lt hx]
  simp only [rotr32, rotr, lx, e, ones_shr hn, mask_eq_mod, low_bits_shl hn]

theorem add_lt (a b : Nat) : add a b < 2 ^ 32 := Nat.mod_lt _ (by decide)

theorem complement_eq {x : Nat} (hx : x < 2 ^ 32) : x ^^^ 0xFFFFFFFF = complement x :=
  xor_ones (n := 32) hx

/-! ### Padding: `padded_byte` reads the FIPS padded message -/

theorem pad_length (data : List Nat) :
    (pad data).length = ((data.length + 72) >>> 6) * 64 := by
  simp only [pad, List.length_append, List.length_replicate, lengthOctets, List.length_map,
    List.length_cons, List.length_nil, zeroOctets, shr_eq_div]
  omega

theorem lowByte_eq (w : Nat) : lowByte w = w % 256 := mask_eq_mod w 8

theorem getD_lengthOctets (l j : Nat) (hj : j < 8) :
    (lengthOctets l).getD j 0 = lowByte (l >>> (56 - 8 * j)) := by
  rw [lowByte_eq]
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
    h | h | h | h | h | h | h | h <;> subst h <;> rfl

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

theorem paddedByte_eq (data : List Nat) (p : Nat) (h1 : 1 ≤ p)
    (h2 : p ≤ ((data.length + 72) >>> 6) * 64) :
    paddedByte data data.length (((data.length + 72) >>> 6) * 64) (data.length * 8) p =
      (pad data).getD (p - 1) 0 := by
  have hz : ((data.length + 72) >>> 6) * 64 = data.length + 9 + zeroOctets data.length := by
    simp only [zeroOctets, shr_eq_div]; omega
  generalize ((data.length + 72) >>> 6) * 64 = total at hz h2 ⊢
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
  have j8 : j < 8 := by omega
  have e : p - 1 - (data.length + 1 + zeroOctets data.length) = 7 - j := by omega
  rw [e, getD_lengthOctets _ _ (by omega), (by omega : 56 - 8 * (7 - j) = 8 * j), Nat.mul_comm 8]
  subst hj
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
    h | h | h | h | h | h | h | h <;> subst h <;> simp

/-! ### Parsing: the first sixteen schedule words are the block's words -/

/-- Word `i` of the 64-octet block at octet `base` of `P`. -/
def blockWords (P : List Nat) (base : Nat) : List Nat :=
  (List.range 16).map fun i =>
    word (P.getD (base + 4 * i) 0) (P.getD (base + 4 * i + 1) 0) (P.getD (base + 4 * i + 2) 0)
      (P.getD (base + 4 * i + 3) 0)

theorem words_eq : ∀ (xs : List Nat), words xs =
    (List.range (xs.length / 4)).map fun i =>
      word (xs.getD (4 * i) 0) (xs.getD (4 * i + 1) 0) (xs.getD (4 * i + 2) 0) (xs.getD (4 * i + 3) 0)
  | b0 :: b1 :: b2 :: b3 :: rest => by
    rw [words, words_eq rest]
    have e : (b0 :: b1 :: b2 :: b3 :: rest).length / 4 = rest.length / 4 + 1 := by simp; omega
    rw [e, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map]
    congr 1
  | [] => by simp [words]
  | [_] => by simp [words]
  | [_, _] => by simp [words]
  | [_, _, _] => by simp [words]

theorem blocks_eq : ∀ (k : Nat) (P : List Nat),
    blocks k P = (List.range k).map fun i => (P.drop (64 * i)).take 64
  | 0, _ => rfl
  | k + 1, P => by
    rw [blocks, blocks_eq k, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, Nat.mul_zero, List.drop_zero]
    congr 1
    apply List.map_congr_left
    intro i _
    simp only [Function.comp, List.drop_drop]
    congr 2; omega

theorem words_block (P : List Nat) (base : Nat) (h : base + 64 ≤ P.length) :
    words ((P.drop base).take 64) = blockWords P base := by
  rw [words_eq, blockWords]
  have l : ((P.drop base).take 64).length / 4 = 16 := by simp; omega
  rw [l]
  apply List.map_congr_left
  intro i hi
  have hi : i < 16 := List.mem_range.mp hi
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop]
  rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega)]
  simp only [Nat.add_assoc]

theorem foldl_append_map (f : Nat → Nat) : ∀ (l : List Nat) (acc : List Nat),
    l.foldl (fun s t => s ++ [f t]) acc = acc ++ l.map f
  | [], acc => by simp
  | t :: l, acc => by simp [foldl_append_map f l]

theorem scheduleInit_eq (data : List Nat) (blk : Nat) (h1 : 1 ≤ blk)
    (h2 : blk ≤ (data.length + 72) >>> 6) :
    scheduleInit data data.length (((data.length + 72) >>> 6) * 64) (data.length * 8) blk =
      blockWords (pad data) ((blk - 1) * 64) := by
  rw [scheduleInit, foldl_append_map, List.nil_append, blockWords, List.range'_eq_map_range,
    List.map_map]
  apply List.map_congr_left
  intro i hi
  have hi : i < 16 := List.mem_range.mp hi
  simp only [Function.comp, word32At, word]
  have q : ∀ j, j < 4 → paddedByte data data.length (((data.length + 72) >>> 6) * 64) (data.length * 8)
      ((blk - 1) * 64 + (1 + i - 1) * 4 + 1 + j) = (pad data).getD ((blk - 1) * 64 + 4 * i + j) 0 := by
    intro j hj
    rw [paddedByte_eq data _ (by omega) (by omega)]
    congr 1; omega
  have q0 := q 0 (by decide)
  simp only [Nat.add_zero] at q0
  rw [q0, q 1 (by decide), q 2 (by decide), q 3 (by decide)]

/-! ### The schedule extension -/

def Bounded (s : List Nat) : Prop := ∀ w ∈ s, w < 2 ^ 32

theorem at1_lt {s : List Nat} (h : Bounded s) (k : Nat) : at1 s k < 2 ^ 32 := by
  unfold at1
  rw [List.getD_eq_getElem?_getD]
  cases e : s[k - 1]? with
  | none => simp
  | some w => exact h w (List.mem_of_getElem? e)

theorem sigma0I_eq {x : Nat} (hx : x < 2 ^ 32) : sigma0I x = smallSigma0 x := by
  simp only [sigma0I, smallSigma0, shr, rotr32_eq hx (by decide : 7 ≤ 32), rotr32_eq hx (by decide : 18 ≤ 32)]

theorem sigma1I_eq {x : Nat} (hx : x < 2 ^ 32) : sigma1I x = smallSigma1 x := by
  simp only [sigma1I, smallSigma1, shr, rotr32_eq hx (by decide : 17 ≤ 32), rotr32_eq hx (by decide : 19 ≤ 32)]

theorem scheduleStep_eq (s : List Nat) (t : Nat) (hb : Bounded s) (ht : s.length + 1 = t) (h17 : 17 ≤ t) :
    scheduleStep s t = extend s := by
  simp only [scheduleStep, extend, add32_eq, sigma0I_eq (at1_lt hb _), sigma1I_eq (at1_lt hb _)]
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

theorem word_lt {b0 b1 b2 b3 : Nat} (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256) :
    word b0 b1 b2 b3 < 2 ^ 32 := by
  simp only [word]; omega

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

/-! ### Rounds -/

def VarsBounded (v : Vars) : Prop :=
  v.a < 2 ^ 32 ∧ v.b < 2 ^ 32 ∧ v.c < 2 ^ 32 ∧ v.d < 2 ^ 32 ∧
    v.e < 2 ^ 32 ∧ v.f < 2 ^ 32 ∧ v.g < 2 ^ 32 ∧ v.h < 2 ^ 32

theorem roundI_eq (k s : List Nat) (v : Vars) (t : Nat) (hv : VarsBounded v) :
    roundI k s v t = round v (at1 k t) (at1 s t) := by
  obtain ⟨ha, -, -, -, he, -, -, -⟩ := hv
  simp only [roundI, round, temp1I, add32_eq, bigS1I, bigSigma1, bigS0I, bigSigma0, choiceI, ch,
    majorityI, maj, complement_eq he,
    rotr32_eq he (by decide : 6 ≤ 32), rotr32_eq he (by decide : 11 ≤ 32), rotr32_eq he (by decide : 25 ≤ 32),
    rotr32_eq ha (by decide : 2 ≤ 32), rotr32_eq ha (by decide : 13 ≤ 32), rotr32_eq ha (by decide : 22 ≤ 32)]
  congr 1 <;> simp only [add] <;> omega

theorem round_bounded (v : Vars) (k w : Nat) (hv : VarsBounded v) : VarsBounded (round v k w) := by
  obtain ⟨ha, hb, hc, hd, he, hf, hg, hh⟩ := hv
  exact ⟨add_lt _ _, ha, hb, hc, add_lt _ _, he, hf, hg⟩

theorem foldl_congr_inv {α β : Type} (P : β → Prop) (f g : β → α → β)
    (hP : ∀ b a, P b → P (g b a)) (hfg : ∀ b a, P b → f b a = g b a) :
    ∀ (l : List α) (b : β), P b → l.foldl f b = l.foldl g b
  | [], _, _ => rfl
  | a :: l, b, hb => by
    rw [List.foldl_cons, List.foldl_cons, hfg b a hb]
    exact foldl_congr_inv P f g hP hfg l _ (hP b a hb)

theorem rounds_eq (s : List Nat) (v : Vars) (hv : VarsBounded v) :
    (List.range' 1 64).foldl (roundI k256 s) v = rounds s v := by
  rw [List.range'_eq_map_range, List.foldl_map, rounds]
  apply foldl_congr_inv VarsBounded _ _ (fun b a hb => round_bounded b _ _ hb) _ _ _ hv
  intro b t hb
  rw [roundI_eq _ _ _ _ hb]
  simp only [at1, Nat.add_sub_cancel_left, k256]

theorem rounds_bounded (s : List Nat) (v : Vars) (hv : VarsBounded v) : VarsBounded (rounds s v) := by
  unfold rounds
  generalize List.range 64 = l
  induction l generalizing v with
  | nil => exact hv
  | cons t l ih => exact ih _ (round_bounded _ _ _ hv)

/-! ### Blocks -/

theorem ofList_toList (v : Vars) : Vars.ofList v.toList = v := rfl

theorem blockStep_eq (data : List Nat) (hd : ∀ b ∈ data, b < 256) (h : Vars) (hv : VarsBounded h)
    (blk : Nat) (h1 : 1 ≤ blk) (h2 : blk ≤ (data.length + 72) >>> 6) :
    (blockStep data data.length (((data.length + 72) >>> 6) * 64) (data.length * 8) h blk).toList =
      compress h.toList (((pad data).drop (64 * (blk - 1))).take 64) ∧
    VarsBounded (blockStep data data.length (((data.length + 72) >>> 6) * 64) (data.length * 8) h blk) := by
  have hP := pad_octets data hd
  have init := scheduleInit_eq data blk h1 h2
  have wb := words_block (pad data) ((blk - 1) * 64) (by rw [pad_length]; simp only [shr_eq_div] at h2 ⊢; omega)
  have sched : (List.range' 17 48).foldl scheduleStep
      (scheduleInit data data.length (((data.length + 72) >>> 6) * 64) (data.length * 8) blk) =
      schedule (words (((pad data).drop (64 * (blk - 1))).take 64)) := by
    rw [init, Nat.mul_comm 64, wb, schedule]
    apply schedule_loop 48 _ 17 (blockWords_bounded hP _) _ (by decide)
    simp [blockWords]
  have r := rounds_eq ((List.range' 17 48).foldl scheduleStep
      (scheduleInit data data.length (((data.length + 72) >>> 6) * 64) (data.length * 8) blk)) h hv
  have rb := rounds_bounded ((List.range' 17 48).foldl scheduleStep
      (scheduleInit data data.length (((data.length + 72) >>> 6) * 64) (data.length * 8) blk)) h hv
  rw [sched] at r rb
  simp only [blockStep, compress, r, sched, ofList_toList]
  constructor
  · simp only [Vars.toList, List.zipWith_cons_cons, List.zipWith_nil_left, add32_eq, add, Nat.add_comm]
  · simp only [VarsBounded, add32_eq]
    exact ⟨add_lt _ _, add_lt _ _, add_lt _ _, add_lt _ _, add_lt _ _, add_lt _ _, add_lt _ _, add_lt _ _⟩

theorem foldl_rel {α β γ : Type} (R : β → γ → Prop) (f : β → α → β) (g : γ → α → γ) (l : List α)
    (h : ∀ b c a, a ∈ l → R b c → R (f b a) (g c a)) : ∀ b c, R b c → R (l.foldl f b) (l.foldl g c) := by
  induction l with
  | nil => intro b c hr; exact hr
  | cons a l ih =>
    intro b c hr
    exact ih (fun b c x hx => h b c x (List.mem_cons_of_mem _ hx)) _ _ (h b c a (List.mem_cons_self) hr)

theorem words32Bytes_eq : ∀ (ws : List Nat) (acc : List Nat),
    ws.foldl (fun out w => out ++ [lowByte (w >>> 24)] ++ [lowByte (w >>> 16)] ++ [lowByte (w >>> 8)] ++
      [lowByte w]) acc = acc ++ ws.flatMap wordOctets
  | [], acc => by simp
  | w :: ws, acc => by
    rw [List.foldl_cons, words32Bytes_eq ws]
    simp only [List.flatMap_cons, wordOctets, lowByte_eq,
      List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append,
      Nat.shiftRight_zero]

/-- **The Brava SHA-256 is FIPS 180-4 SHA-256**, for every message of octets. -/
theorem sha256Bytes_eq (data : List Nat) (hd : ∀ b ∈ data, b < 256) :
    sha256Bytes data = sha256 data := by
  simp only [sha256Bytes, sha256, pad_length, Nat.mul_div_cancel _ (by decide : 0 < 64)]
  rw [blocks_eq, List.foldl_map, List.range'_eq_map_range, List.foldl_map]
  have := foldl_rel (fun (v : Vars) (H : List Nat) => H = v.toList ∧ VarsBounded v)
    (fun v i => blockStep data data.length (((data.length + 72) >>> 6) * 64) (data.length * 8) v (1 + i))
    (fun H i => compress H (((pad data).drop (64 * i)).take 64)) (List.range ((data.length + 72) >>> 6))
    (by
      intro v H i hi ⟨e, hv⟩
      have hi := List.mem_range.mp hi
      obtain ⟨q, b⟩ := blockStep_eq data hd v hv (1 + i) (by omega) (by omega)
      rw [Nat.add_sub_cancel_left] at q
      exact ⟨by rw [e, q], b⟩)
    initial H0 ⟨rfl, by unfold VarsBounded initial; decide⟩
  rw [this.1, words32Bytes, words32Bytes_eq, List.nil_append]
  rfl

end NetCrypto.Sha256Impl
