import NetCrypto.Poly1305Spec
import NetCrypto.WordLemmas

/-!
The Brava Poly1305 (`standard_source/Poly1305Core/poly_1305_core.brava`,
radix `2^26`) as a Lean model, and the proof that `authenticate`
computes the RFC 8439 `poly1305_mac` of `Poly1305Spec.lean` for every
32-octet key and every message.

Main theorem: `authenticate_eq`. The steps: `inputLimbs_value` (a block
of at most 16 octets in five limbs), `clampFactor_value`,
`addBlock_value` (one block: `(a + n) * r` modulo `p`, with the limb
bounds that keep every Brava range and `Word64` in range),
`canonical_value` (full reduction modulo `p`) and `finalTag_eq`.
-/
namespace NetCrypto.Poly1305Impl
open NetCrypto.Poly1305Spec NetCrypto.WordLemmas

/-! ### The Brava functions -/

/-- `Limbs`. -/
structure Limbs where
  l0 : Nat
  l1 : Nat
  l2 : Nat
  l3 : Nat
  l4 : Nat

/-- `LIMB_MASK = 2 ** 26 - 1`. -/
def limbMask : Nat := 67108863
/-- `LOOSE_LIMB_MASK = 2 ** 27 - 1`. -/
def looseMask : Nat := 134217727
/-- `WORD_MASK = 2 ** 32 - 1`. -/
def wordMask : Nat := 4294967295
/-- `CarryWord'last = 2 ** 38 - 1`. -/
def carryLast : Nat := 274877906943
def clampA : Nat := 0x3FFFFFF
def clampB : Nat := 0x3FFFF03
def clampC : Nat := 0x3FFC0FF
def clampD : Nat := 0x3F03FFF
def clampE : Nat := 0x00FFFFF
/-- `FULL_BLOCK_MARKER = 2 ** (16 * 8 - 4 * 26)`. -/
def marker : Nat := 16777216

/-- `read_word_le`: four octets from `skip`, little-endian; a missing
octet (past the end) contributes nothing. -/
def readWordLe (bytes : List Nat) (skip : Nat) : Nat :=
  (List.range' 1 4).foldl
    (fun word i => match bytes[skip + i - 1]? with
      | some octet => word ||| (octet <<< ((i - 1) * 8))
      | none => word) 0

/-- `write_word_le`: the four low octets of `word`, little-endian. -/
def writeWordLe (word : Nat) : List Nat :=
  ((List.range' 1 4).foldl (fun (bp : List Nat × Nat) _ => (bp.1 ++ [bp.2 &&& 255], bp.2 >>> 8)) ([], word)).1

/-- `next_limb`. -/
def nextLimb (low high crossover : Nat) : Nat :=
  ((low >>> (32 - crossover)) ||| ((high &&& wordMask) <<< crossover)) &&& limbMask

/-- `input_limbs` (`spill = 32 - 26 = 6`). -/
def inputLimbs (bytes : List Nat) : Limbs :=
  let word0 := readWordLe bytes 0
  let word1 := readWordLe bytes 4
  let word2 := readWordLe bytes (4 * 2)
  let word3 := readWordLe bytes (4 * 3)
  ⟨word0 &&& limbMask, nextLimb word0 word1 6, nextLimb word1 word2 (6 * 2), nextLimb word2 word3 (6 * 3),
   word3 >>> (32 - 6 * 4)⟩

/-- `clamp_factor` (the key's first 16 octets, `left(key, 16)`). -/
def clampFactor (key : List Nat) : Limbs :=
  let words := inputLimbs (key.take 16)
  ⟨words.l0 &&& clampA, words.l1 &&& clampB, words.l2 &&& clampC, words.l3 &&& clampD, words.l4 &&& clampE⟩

/-- `tight`. -/
def tight (v : Nat) : Nat := v &&& limbMask
/-- `carry`. -/
def carry (v : Nat) : Nat := (v >>> 26) &&& carryLast

/-- The five product sums of `add_block` (`sb5 = rb * 5`, …). -/
def productA (sa sb sc sd se ra sb5 sc5 sd5 se5 : Nat) : Nat := sa * ra + sb * se5 + sc * sd5 + sd * sc5 + se * sb5
def productB (sa sb sc sd se ra rb sc5 sd5 se5 : Nat) : Nat := sa * rb + sb * ra + sc * se5 + sd * sd5 + se * sc5
def productC (sa sb sc sd se ra rb rc sd5 se5 : Nat) : Nat := sa * rc + sb * rb + sc * ra + sd * se5 + se * sd5
def productD (sa sb sc sd se ra rb rc rd se5 : Nat) : Nat := sa * rd + sb * rc + sc * rb + sd * ra + se * se5
def productE (sa sb sc sd se ra rb rc rd re : Nat) : Nat := sa * re + sb * rd + sc * rc + sd * rb + se * ra

/-- `add_block`. -/
def addBlock (accum input factor : Limbs) : Limbs :=
  let sumA := tight accum.l0 + tight input.l0
  let sumB := (accum.l1 &&& 0x07FFFFFF) + tight input.l1
  let sumC := tight accum.l2 + tight input.l2
  let sumD := tight accum.l3 + tight input.l3
  let sumE := tight accum.l4 + tight input.l4
  let ra := tight (factor.l0 &&& clampA)
  let rb := tight (factor.l1 &&& clampB)
  let rc := tight (factor.l2 &&& clampC)
  let rd := tight (factor.l3 &&& clampD)
  let re := tight (factor.l4 &&& clampE)
  let sb := rb * 5
  let sc := rc * 5
  let sd := rd * 5
  let se := re * 5
  let mulA := productA sumA sumB sumC sumD sumE ra sb sc sd se
  let mulB := productB sumA sumB sumC sumD sumE ra rb sc sd se + carry mulA
  let mulC := productC sumA sumB sumC sumD sumE ra rb rc sd se + carry mulB
  let mulD := productD sumA sumB sumC sumD sumE ra rb rc rd se + carry mulC
  let mulE := productE sumA sumB sumC sumD sumE ra rb rc rd re + carry mulD
  let folded := (mulA &&& limbMask) + carry mulE * 5
  ⟨folded &&& limbMask, (mulB &&& limbMask) + carry folded, mulC &&& limbMask, mulD &&& limbMask,
   mulE &&& limbMask⟩

/-- The block of `absorb` (`padded` is `FALSE` on the `authenticate` path). -/
def blockLimbs (input : List Nat) (padded : Bool) : Limbs :=
  if input.length = 16 ∨ padded = true then
    let raw := inputLimbs input
    { raw with l4 := (raw.l4 &&& 0xFFFFFF) ||| marker }
  else inputLimbs (input ++ [1])

/-- The `while consumed < size` loop of `absorb`; `fuel` bounds the
iterations (each consumes at least one octet). `slice(data, a..b)` is
`(data.drop (a - 1)).take (b - a + 1)`. -/
def absorbLoop (factor : Limbs) (data : List Nat) (padded : Bool) : Nat → Nat → Limbs → Limbs
  | 0, _, accum => accum
  | fuel + 1, consumed, accum =>
    if consumed < data.length then
      let through := if data.length - consumed > 16 then consumed + 16 else data.length
      let input := (data.drop consumed).take (through - consumed)
      absorbLoop factor data padded fuel through (addBlock accum (blockLimbs input padded) factor)
    else accum

/-- `absorb`. -/
def absorb (initial factor : Limbs) (data : List Nat) (padded : Bool) : Limbs :=
  absorbLoop factor data padded (data.length + 1) 0 initial

/-- `choose`. -/
def choose (original reduced flag : Nat) : Nat :=
  original ^^^ ((original ^^^ (reduced &&& limbMask)) &&& (limbMask * (flag &&& 1)))

/-- `canonical_limbs`. -/
def canonical (accum : Limbs) : Limbs :=
  let cc := (accum.l2 &&& limbMask) + carry (accum.l1 &&& looseMask)
  let dd := (accum.l3 &&& limbMask) + carry cc
  let ee := (accum.l4 &&& limbMask) + carry dd
  let aa := (accum.l0 &&& limbMask) + carry ee * 5
  let bb := (accum.l1 &&& limbMask) + carry aa
  let aa := aa &&& limbMask
  let cc := (cc &&& limbMask) + carry bb
  let bb := bb &&& limbMask
  let dd := (dd &&& limbMask) + carry cc
  let cc := cc &&& limbMask
  let ee := (ee &&& limbMask) + carry dd
  let dd := dd &&& limbMask
  let nextA := aa + 5
  let nextB := bb + carry nextA
  let nextC := cc + carry nextB
  let nextD := dd + carry nextC
  let nextE := ee + carry nextD
  let reduce := carry nextE &&& 1
  ⟨choose aa nextA reduce, choose bb nextB reduce, choose cc nextC reduce, choose dd nextD reduce,
   choose ee nextE reduce⟩

/-- `pack_word`. -/
def packWord (low high leftShift rightShift : Nat) : Nat :=
  ((low >>> rightShift) ||| ((high &&& wordMask) <<< leftShift)) &&& wordMask

/-- The pack of `final_tag` (`spill = 6`). -/
def packOf (w : Limbs) : List Nat :=
  [packWord w.l0 w.l1 26 0, packWord w.l1 w.l2 (26 - 6) 6, packWord w.l2 w.l3 (26 - 6 * 2) (6 * 2),
   packWord w.l3 w.l4 (26 - 6 * 3) (6 * 3)]

/-- The loop `for i in 1..4` of `final_tag`: `(incoming, output)`. -/
def tagLoop (pack pad : List Nat) : Nat × List Nat :=
  (List.range' 1 4).foldl (fun (st : Nat × List Nat) i =>
    let padWord := readWordLe pad ((i - 1) * 4) &&& wordMask
    let sum := pack.getD (i - 1) 0 + padWord + st.1
    ((sum >>> 32) &&& 1, st.2 ++ writeWordLe sum)) (0, [])

/-- `final_tag`. -/
def finalTag (accum : Limbs) (pad : List Nat) : List Nat := (tagLoop (packOf (canonical accum)) pad).2

def zero : Limbs := ⟨0, 0, 0, 0, 0⟩

/-- `authenticate`: `right(key, 16)` of a 32-octet key is `key.drop 16`. -/
def authenticate (key data : List Nat) : Option (List Nat) :=
  if key.length ≠ 32 then none
  else some (finalTag (absorb zero (clampFactor key) data false) (key.drop 16))

/-! ### Values -/

def Limbs.value (w : Limbs) : Nat := w.l0 + w.l1 * 2 ^ 26 + w.l2 * 2 ^ 52 + w.l3 * 2 ^ 78 + w.l4 * 2 ^ 104

def Octets (xs : List Nat) : Prop := ∀ b ∈ xs, b < 256

theorem getD_octet {xs : List Nat} (h : Octets xs) (i : Nat) : xs.getD i 0 < 256 := by
  rw [List.getD_eq_getElem?_getD]
  cases e : xs[i]? with
  | none => simp
  | some w => exact h w (List.mem_of_getElem? e)

theorem readWordLe_eq {bytes : List Nat} (h : Octets bytes) (skip : Nat) :
    readWordLe bytes skip = bytes.getD skip 0 + bytes.getD (skip + 1) 0 * 2 ^ 8 +
      bytes.getD (skip + 2) 0 * 2 ^ 16 + bytes.getD (skip + 3) 0 * 2 ^ 24 := by
  have step : ∀ (w k s : Nat), w < 2 ^ s → (match bytes[k]? with
      | some octet => w ||| (octet <<< s)
      | none => w) = w + bytes.getD k 0 * 2 ^ s := by
    intro w k s hw
    rw [List.getD_eq_getElem?_getD]
    cases bytes[k]? with
    | none => simp
    | some o => simp only [Option.getD_some, shl_eq_mul]; exact or_mul_eq_add o hw
  have b0 := getD_octet h skip; have b1 := getD_octet h (skip + 1)
  have b2 := getD_octet h (skip + 2); have b3 := getD_octet h (skip + 3)
  simp only [readWordLe, List.range', List.foldl_cons, List.foldl_nil, Nat.reduceAdd, Nat.reduceSubDiff,
    Nat.reduceMul, Nat.add_sub_cancel, Nat.sub_self, Nat.zero_mul]
  rw [step 0 _ 0 (by decide), step _ _ 8 (by omega), step _ _ 16 (by omega), step _ _ 24 (by omega)]
  omega

theorem leNum_append (xs ys : List Nat) : leNum (xs ++ ys) = leNum xs + 256 ^ xs.length * leNum ys := by
  induction xs with
  | nil => simp [leNum]
  | cons x xs ih => simp only [List.cons_append, leNum, ih, List.length_cons, Nat.pow_succ]; grind

theorem leNum_four (bs : List Nat) :
    leNum bs = bs.getD 0 0 + bs.getD 1 0 * 2 ^ 8 + bs.getD 2 0 * 2 ^ 16 + bs.getD 3 0 * 2 ^ 24 +
      2 ^ 32 * leNum (bs.drop 4) := by
  match bs with
  | [] => simp [leNum]
  | [a] => simp [leNum]
  | [a, b] => simp [leNum]; omega
  | [a, b, c] => simp [leNum]; omega
  | a :: b :: c :: d :: rest => simp [leNum]; omega

theorem leNum_words (bs : List Nat) (hl : bs.length ≤ 16) :
    leNum bs = (bs.getD 0 0 + bs.getD 1 0 * 2 ^ 8 + bs.getD 2 0 * 2 ^ 16 + bs.getD 3 0 * 2 ^ 24) +
      (bs.getD 4 0 + bs.getD 5 0 * 2 ^ 8 + bs.getD 6 0 * 2 ^ 16 + bs.getD 7 0 * 2 ^ 24) * 2 ^ 32 +
      (bs.getD 8 0 + bs.getD 9 0 * 2 ^ 8 + bs.getD 10 0 * 2 ^ 16 + bs.getD 11 0 * 2 ^ 24) * 2 ^ 64 +
      (bs.getD 12 0 + bs.getD 13 0 * 2 ^ 8 + bs.getD 14 0 * 2 ^ 16 + bs.getD 15 0 * 2 ^ 24) * 2 ^ 96 := by
  rw [leNum_four bs, leNum_four (bs.drop 4), leNum_four ((bs.drop 4).drop 4),
    leNum_four (((bs.drop 4).drop 4).drop 4)]
  have : bs.drop 16 = [] := by simp; omega
  simp only [List.drop_drop, Nat.reduceAdd, this, leNum, List.drop_drop, List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.reduceAdd]
  omega

theorem limbMask_eq (x : Nat) : x &&& limbMask = x % 2 ^ 26 := mask_eq_mod x 26
theorem wordMask_eq (x : Nat) : x &&& wordMask = x % 2 ^ 32 := mask_eq_mod x 32

theorem readWordLe_lt {bytes : List Nat} (h : Octets bytes) (skip : Nat) : readWordLe bytes skip < 2 ^ 32 := by
  rw [readWordLe_eq h]
  have := getD_octet h skip; have := getD_octet h (skip + 1); have := getD_octet h (skip + 2)
  have := getD_octet h (skip + 3)
  omega

theorem nextLimb_eq {low : Nat} (hl : low < 2 ^ 32) (high c : Nat) (hc : c ≤ 32) :
    nextLimb low high c = (low / 2 ^ (32 - c) + high % 2 ^ 32 * 2 ^ c) % 2 ^ 26 := by
  unfold nextLimb
  rw [wordMask_eq, limbMask_eq, shl_eq_mul, or_mul_eq_add _ (shr_lt hl hc), shr_eq_div]

/-- Five limbs in their bounds: the first four below `2^26`, the last
below `2^b`. -/
def Tight (w : Limbs) (b : Nat) : Prop := w.l0 < 2 ^ 26 ∧ w.l1 < 2 ^ 26 ∧ w.l2 < 2 ^ 26 ∧ w.l3 < 2 ^ 26 ∧ w.l4 < 2 ^ b

/-- The bits `j … j + k - 1` of `x + y * 2^j` above a low part `x < 2^j`. -/
theorem mod_mix {x : Nat} (y : Nat) {j : Nat} (hx : x < 2 ^ j) (k : Nat) :
    (x + y * 2 ^ j) % 2 ^ (j + k) = x + (y % 2 ^ k) * 2 ^ j := by
  rw [Nat.pow_add, Nat.mod_mul, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx,
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos j), Nat.div_eq_of_lt hx, Nat.zero_add, Nat.mul_comm]

theorem div_lt_of {x n m : Nat} (h : x < 2 ^ (n + m)) : x / 2 ^ n < 2 ^ m := by
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n), ← Nat.pow_add, Nat.add_comm]; exact h

/-- `input_limbs` of at most 16 octets: their little-endian number, in
limbs of 26 bits (the last of 24). -/
theorem inputLimbs_value (bytes : List Nat) (h : Octets bytes) (hl : bytes.length ≤ 16) :
    (inputLimbs bytes).value = leNum bytes ∧ Tight (inputLimbs bytes) 24 := by
  have w0 := readWordLe_lt h 0; have w1 := readWordLe_lt h 4
  have w2 := readWordLe_lt h (4 * 2); have w3 := readWordLe_lt h (4 * 3)
  have e := leNum_words bytes hl
  rw [← readWordLe_eq h 0] at e
  rw [show bytes.getD 4 0 + bytes.getD 5 0 * 2 ^ 8 + bytes.getD 6 0 * 2 ^ 16 + bytes.getD 7 0 * 2 ^ 24 =
    readWordLe bytes 4 from (readWordLe_eq h 4).symm] at e
  rw [show bytes.getD 8 0 + bytes.getD 9 0 * 2 ^ 8 + bytes.getD 10 0 * 2 ^ 16 + bytes.getD 11 0 * 2 ^ 24 =
    readWordLe bytes (4 * 2) from (readWordLe_eq h 8).symm] at e
  rw [show bytes.getD 12 0 + bytes.getD 13 0 * 2 ^ 8 + bytes.getD 14 0 * 2 ^ 16 + bytes.getD 15 0 * 2 ^ 24 =
    readWordLe bytes (4 * 3) from (readWordLe_eq h 12).symm] at e
  simp only [inputLimbs, Limbs.value, Tight, limbMask_eq, nextLimb_eq w0 _ 6 (by decide),
    nextLimb_eq w1 _ (6 * 2) (by decide), nextLimb_eq w2 _ (6 * 3) (by decide), shr_eq_div]
  rw [e]
  generalize readWordLe bytes 0 = a at w0 ⊢
  generalize readWordLe bytes 4 = b at w1 ⊢
  generalize readWordLe bytes (4 * 2) = c at w2 ⊢
  generalize readWordLe bytes (4 * 3) = d at w3 ⊢
  rw [Nat.mod_eq_of_lt w1, Nat.mod_eq_of_lt w2, Nat.mod_eq_of_lt w3]
  have m1 := mod_mix b (div_lt_of (n := 26) (m := 6) w0) 20
  have m2 := mod_mix c (div_lt_of (n := 20) (m := 12) w1) 14
  have m3 := mod_mix d (div_lt_of (n := 14) (m := 18) w2) 8
  simp only [Nat.reduceAdd, Nat.reduceSub] at m1 m2 m3 ⊢
  rw [m1, m2, m3]
  refine ⟨?_, Nat.mod_lt _ (by decide), ?_, ?_, ?_, div_lt_of (n := 8) (m := 24) w3⟩
  · have da := Nat.mod_add_div a (2 ^ 26); have db := Nat.mod_add_div b (2 ^ 20)
    have dc := Nat.mod_add_div c (2 ^ 14); have dd := Nat.mod_add_div d (2 ^ 8)
    generalize a % 2 ^ 26 = a0 at da ⊢; generalize a / 2 ^ 26 = a1 at da ⊢
    generalize b % 2 ^ 20 = b0 at db ⊢; generalize b / 2 ^ 20 = b1 at db ⊢
    generalize c % 2 ^ 14 = c0 at dc ⊢; generalize c / 2 ^ 14 = c1 at dc ⊢
    generalize d % 2 ^ 8 = d0 at dd ⊢; generalize d / 2 ^ 8 = d1 at dd ⊢
    subst da db dc dd
    simp only [Nat.reducePow]
    omega
  · rw [← m1]; exact Nat.mod_lt _ (by decide)
  · rw [← m2]; exact Nat.mod_lt _ (by decide)
  · rw [← m3]; exact Nat.mod_lt _ (by decide)

/-! ### The clamp -/

theorem nest5 (a b c d e : Nat) : a + b * 2 ^ 26 + c * 2 ^ 52 + d * 2 ^ 78 + e * 2 ^ 104 =
    a + (b + (c + (d + e * 2 ^ 26) * 2 ^ 26) * 2 ^ 26) * 2 ^ 26 := by omega

theorem clampMask_split :
    clampMask = clampA + (clampB + (clampC + (clampD + clampE * 2 ^ 26) * 2 ^ 26) * 2 ^ 26) * 2 ^ 26 := by decide

theorem clamp_limbs (w : Limbs) (hw : Tight w 24) :
    (Limbs.mk (w.l0 &&& clampA) (w.l1 &&& clampB) (w.l2 &&& clampC) (w.l3 &&& clampD) (w.l4 &&& clampE)).value =
      clamp w.value := by
  obtain ⟨b0, b1, b2, b3, b4⟩ := hw
  have cA : clampA < 2 ^ 26 := by decide
  have cB : clampB < 2 ^ 26 := by decide
  have cC : clampC < 2 ^ 26 := by decide
  have cD : clampD < 2 ^ 26 := by decide
  have hM := clampMask_split
  rw [clamp]
  unfold Limbs.value
  generalize clampMask = M at hM ⊢
  generalize clampA = A at cA hM ⊢
  generalize clampB = B at cB hM ⊢
  generalize clampC = C at cC hM ⊢
  generalize clampD = D at cD hM ⊢
  generalize clampE = E at hM ⊢
  subst hM
  rw [nest5, nest5, and_split _ _ b0 cA, and_split _ _ b1 cB, and_split _ _ b2 cC, and_split _ _ b3 cD]

theorem clampFactor_value (key : List Nat) (h : Octets key) :
    (clampFactor key).value = clamp (leNum (key.take 16)) := by
  have ho : Octets (key.take 16) := fun b hb => h b (List.mem_of_mem_take hb)
  obtain ⟨v, t⟩ := inputLimbs_value (key.take 16) ho (by simp only [List.length_take]; omega)
  rw [← v, ← clamp_limbs _ t]
  rfl

/-! ### One block -/

theorem carry_eq {x : Nat} (h : x < 2 ^ 64) : carry x = x / 2 ^ 26 := by
  unfold carry
  rw [show carryLast = 2 ^ 38 - 1 from rfl, mask_eq_mod, shr_eq_div]
  apply Nat.mod_eq_of_lt
  rw [Nat.div_lt_iff_lt_mul (by decide)]; exact h

def AccBound (w : Limbs) : Prop := w.l0 < 2 ^ 26 ∧ w.l1 < 2 ^ 27 ∧ w.l2 < 2 ^ 26 ∧ w.l3 < 2 ^ 26 ∧ w.l4 < 2 ^ 26

/-- The factor as `clamp_factor` returns it. -/
def Clamped (f : Limbs) : Prop :=
  f.l0 &&& clampA = f.l0 ∧ f.l1 &&& clampB = f.l1 ∧ f.l2 &&& clampC = f.l2 ∧ f.l3 &&& clampD = f.l3 ∧
    f.l4 &&& clampE = f.l4

theorem clampFactor_clamped (key : List Nat) : Clamped (clampFactor key) := by
  simp only [Clamped, clampFactor, Nat.and_assoc, Nat.and_self, and_self]

theorem and_le {x c : Nat} (h : x &&& c = x) : x ≤ c := h ▸ Nat.and_le_right

theorem block_identity (s0 s1 s2 s3 s4 r0 r1 r2 r3 r4 PA PB PC PD PE qa ra qb rb qc rc qd rd qe re qf rf : Nat)
    (hPA : PA = s0 * r0 + s1 * (r4 * 5) + s2 * (r3 * 5) + s3 * (r2 * 5) + s4 * (r1 * 5))
    (hPB : PB = s0 * r1 + s1 * r0 + s2 * (r4 * 5) + s3 * (r3 * 5) + s4 * (r2 * 5))
    (hPC : PC = s0 * r2 + s1 * r1 + s2 * r0 + s3 * (r4 * 5) + s4 * (r3 * 5))
    (hPD : PD = s0 * r3 + s1 * r2 + s2 * r1 + s3 * r0 + s4 * (r4 * 5))
    (hPE : PE = s0 * r4 + s1 * r3 + s2 * r2 + s3 * r1 + s4 * r0)
    (dA : PA = ra + qa * 2 ^ 26) (dB : PB + qa = rb + qb * 2 ^ 26) (dC : PC + qb = rc + qc * 2 ^ 26)
    (dD : PD + qc = rd + qd * 2 ^ 26) (dE : PE + qd = re + qe * 2 ^ 26) (dF : ra + qe * 5 = rf + qf * 2 ^ 26) :
    rf + (rb + qf) * 2 ^ 26 + rc * 2 ^ 52 + rd * 2 ^ 78 + re * 2 ^ 104 +
      p * (qe + (s1 * r4 + s2 * r3 + s3 * r2 + s4 * r1) + (s2 * r4 + s3 * r3 + s4 * r2) * 2 ^ 26 +
        (s3 * r4 + s4 * r3) * 2 ^ 52 + s4 * r4 * 2 ^ 78) =
    (s0 + s1 * 2 ^ 26 + s2 * 2 ^ 52 + s3 * 2 ^ 78 + s4 * 2 ^ 104) *
      (r0 + r1 * 2 ^ 26 + r2 * 2 ^ 52 + r3 * 2 ^ 78 + r4 * 2 ^ 104) := by
  subst hPA hPB hPC hPD hPE
  unfold p
  grind

theorem prod_le {a b A B : Nat} (ha : a ≤ A) (hb : b ≤ B) : a * b ≤ A * B := Nat.mul_le_mul ha hb

/-- **One block of `add_block`**: the result is `(a + n) * r` modulo `p`,
and its limbs stay in bounds; on the way every `Word64` stays below
`2^64` (so `carry` is the quotient by `2^26`), every `Multiplicand`
below `2^29` and every `CarryWord` below `2^38` (`addBlock_ranges`). -/
theorem addBlock_value (acc inp f : Limbs) (ha : AccBound acc) (hi : Tight inp 25) (hf : Clamped f) :
    (∃ k, (addBlock acc inp f).value + p * k = (acc.value + inp.value) * f.value) ∧
      AccBound (addBlock acc inp f) := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := ha
  obtain ⟨i0, i1, i2, i3, i4⟩ := hi
  obtain ⟨f0, f1, f2, f3, f4⟩ := hf
  have g0 := and_le f0; have g1 := and_le f1; have g2 := and_le f2; have g3 := and_le f3; have g4 := and_le f4
  have c0 : clampA ≤ 2 ^ 26 - 1 := by decide
  have c1 : clampB ≤ 2 ^ 26 - 1 := by decide
  have c2 : clampC ≤ 2 ^ 26 - 1 := by decide
  have c3 : clampD ≤ 2 ^ 26 - 1 := by decide
  have c4 : clampE ≤ 2 ^ 26 - 1 := by decide
  have t : ∀ x, x < 2 ^ 26 → tight x = x := fun x hx => by rw [tight, limbMask_eq, Nat.mod_eq_of_lt hx]
  have l1 : acc.l1 &&& 0x07FFFFFF = acc.l1 := by
    rw [show (0x07FFFFFF : Nat) = 2 ^ 27 - 1 from rfl, mask_eq_mod, Nat.mod_eq_of_lt a1]
  have hS : acc.value + inp.value = (acc.l0 + inp.l0) + (acc.l1 + inp.l1) * 2 ^ 26 + (acc.l2 + inp.l2) * 2 ^ 52 +
      (acc.l3 + inp.l3) * 2 ^ 78 + (acc.l4 + inp.l4) * 2 ^ 104 := by rw [Limbs.value, Limbs.value]; omega
  have hR : f.value = f.l0 + f.l1 * 2 ^ 26 + f.l2 * 2 ^ 52 + f.l3 * 2 ^ 78 + f.l4 * 2 ^ 104 := by rw [Limbs.value]
  rw [hS, hR, addBlock]
  simp only [f0, f1, f2, f3, f4, l1, t _ a0, t _ a2, t _ a3, t _ a4, t _ i0, t _ i1, t _ i2, t _ i3,
    t _ (Nat.lt_of_lt_of_le i4 (by decide)), t _ (by omega : f.l0 < 2 ^ 26),
    t _ (by omega : f.l1 < 2 ^ 26), t _ (by omega : f.l2 < 2 ^ 26),
    t _ (by omega : f.l3 < 2 ^ 26), t _ (by omega : f.l4 < 2 ^ 26), limbMask_eq]
  have hs0 : acc.l0 + inp.l0 ≤ 2 ^ 27 := by omega
  have hs1 : acc.l1 + inp.l1 ≤ 2 ^ 28 := by omega
  have hs2 : acc.l2 + inp.l2 ≤ 2 ^ 27 := by omega
  have hs3 : acc.l3 + inp.l3 ≤ 2 ^ 27 := by omega
  have hs4 : acc.l4 + inp.l4 ≤ 2 ^ 27 := by omega
  have hr0 : f.l0 ≤ 2 ^ 26 := by omega
  have hr1 : f.l1 ≤ 2 ^ 26 := by omega
  have hr2 : f.l2 ≤ 2 ^ 26 := by omega
  have hr3 : f.l3 ≤ 2 ^ 26 := by omega
  have hr4 : f.l4 ≤ 2 ^ 26 := by omega
  generalize acc.l0 + inp.l0 = s0 at hs0 ⊢
  generalize acc.l1 + inp.l1 = s1 at hs1 ⊢
  generalize acc.l2 + inp.l2 = s2 at hs2 ⊢
  generalize acc.l3 + inp.l3 = s3 at hs3 ⊢
  generalize acc.l4 + inp.l4 = s4 at hs4 ⊢
  generalize f.l0 = r0 at hr0 ⊢
  generalize f.l1 = r1 at hr1 ⊢
  generalize f.l2 = r2 at hr2 ⊢
  generalize f.l3 = r3 at hr3 ⊢
  generalize f.l4 = r4 at hr4 ⊢
  have m5 : ∀ r, r ≤ 2 ^ 26 → r * 5 ≤ 2 ^ 26 * 5 := fun r h => Nat.mul_le_mul_right 5 h
  -- each product sum is below 2^60
  have bound : ∀ (x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 : Nat), x0 ≤ 2 ^ 28 → x1 ≤ 2 ^ 28 → x2 ≤ 2 ^ 28 → x3 ≤ 2 ^ 28 →
      x4 ≤ 2 ^ 28 → y0 ≤ 2 ^ 26 * 5 → y1 ≤ 2 ^ 26 * 5 → y2 ≤ 2 ^ 26 * 5 → y3 ≤ 2 ^ 26 * 5 → y4 ≤ 2 ^ 26 * 5 →
      x0 * y0 + x1 * y1 + x2 * y2 + x3 * y3 + x4 * y4 < 2 ^ 60 := by
    intro x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 h0 h1 h2 h3 h4 k0 k1 k2 k3 k4
    have := prod_le h0 k0; have := prod_le h1 k1; have := prod_le h2 k2; have := prod_le h3 k3
    have := prod_le h4 k4
    omega
  have pA := bound s0 s1 s2 s3 s4 r0 (r4 * 5) (r3 * 5) (r2 * 5) (r1 * 5) (by omega) hs1 (by omega) (by omega)
    (by omega) (by omega) (m5 _ hr4) (m5 _ hr3) (m5 _ hr2) (m5 _ hr1)
  have pB := bound s0 s1 s2 s3 s4 r1 r0 (r4 * 5) (r3 * 5) (r2 * 5) (by omega) hs1 (by omega) (by omega)
    (by omega) (by omega) (by omega) (m5 _ hr4) (m5 _ hr3) (m5 _ hr2)
  have pC := bound s0 s1 s2 s3 s4 r2 r1 r0 (r4 * 5) (r3 * 5) (by omega) hs1 (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (m5 _ hr4) (m5 _ hr3)
  have pD := bound s0 s1 s2 s3 s4 r3 r2 r1 r0 (r4 * 5) (by omega) hs1 (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (m5 _ hr4)
  have pE := bound s0 s1 s2 s3 s4 r4 r3 r2 r1 r0 (by omega) hs1 (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have eA : productA s0 s1 s2 s3 s4 r0 (r1 * 5) (r2 * 5) (r3 * 5) (r4 * 5) =
      s0 * r0 + s1 * (r4 * 5) + s2 * (r3 * 5) + s3 * (r2 * 5) + s4 * (r1 * 5) := rfl
  have eB : productB s0 s1 s2 s3 s4 r0 r1 (r2 * 5) (r3 * 5) (r4 * 5) =
      s0 * r1 + s1 * r0 + s2 * (r4 * 5) + s3 * (r3 * 5) + s4 * (r2 * 5) := rfl
  have eC : productC s0 s1 s2 s3 s4 r0 r1 r2 (r3 * 5) (r4 * 5) =
      s0 * r2 + s1 * r1 + s2 * r0 + s3 * (r4 * 5) + s4 * (r3 * 5) := rfl
  have eD : productD s0 s1 s2 s3 s4 r0 r1 r2 r3 (r4 * 5) =
      s0 * r3 + s1 * r2 + s2 * r1 + s3 * r0 + s4 * (r4 * 5) := rfl
  have eE : productE s0 s1 s2 s3 s4 r0 r1 r2 r3 r4 = s0 * r4 + s1 * r3 + s2 * r2 + s3 * r1 + s4 * r0 := rfl
  rw [eA, eB, eC, eD, eE]
  generalize hPA : s0 * r0 + s1 * (r4 * 5) + s2 * (r3 * 5) + s3 * (r2 * 5) + s4 * (r1 * 5) = PA at pA ⊢
  generalize hPB : s0 * r1 + s1 * r0 + s2 * (r4 * 5) + s3 * (r3 * 5) + s4 * (r2 * 5) = PB at pB ⊢
  generalize hPC : s0 * r2 + s1 * r1 + s2 * r0 + s3 * (r4 * 5) + s4 * (r3 * 5) = PC at pC ⊢
  generalize hPD : s0 * r3 + s1 * r2 + s2 * r1 + s3 * r0 + s4 * (r4 * 5) = PD at pD ⊢
  generalize hPE : s0 * r4 + s1 * r3 + s2 * r2 + s3 * r1 + s4 * r0 = PE at pE ⊢
  rw [carry_eq (by omega : PA < 2 ^ 64)]
  rw [carry_eq (by omega : PB + PA / 2 ^ 26 < 2 ^ 64)]
  rw [carry_eq (by omega : PC + (PB + PA / 2 ^ 26) / 2 ^ 26 < 2 ^ 64)]
  rw [carry_eq (by omega : PD + (PC + (PB + PA / 2 ^ 26) / 2 ^ 26) / 2 ^ 26 < 2 ^ 64)]
  rw [carry_eq (by omega : PE + (PD + (PC + (PB + PA / 2 ^ 26) / 2 ^ 26) / 2 ^ 26) / 2 ^ 26 < 2 ^ 64)]
  generalize hmB : PB + PA / 2 ^ 26 = mB
  generalize hmC : PC + mB / 2 ^ 26 = mC
  generalize hmD : PD + mC / 2 ^ 26 = mD
  generalize hmE : PE + mD / 2 ^ 26 = mE
  have mEb : mE < 2 ^ 61 := by omega
  rw [carry_eq (by omega : PA % 2 ^ 26 + mE / 2 ^ 26 * 5 < 2 ^ 64)]
  generalize hfo : PA % 2 ^ 26 + mE / 2 ^ 26 * 5 = fo
  have fob : fo < 2 ^ 26 + 2 ^ 38 := by omega
  refine ⟨⟨mE / 2 ^ 26 + (s1 * r4 + s2 * r3 + s3 * r2 + s4 * r1) + (s2 * r4 + s3 * r3 + s4 * r2) * 2 ^ 26 +
    (s3 * r4 + s4 * r3) * 2 ^ 52 + s4 * r4 * 2 ^ 78, ?_⟩, ?_⟩
  · rw [Limbs.value]
    exact block_identity s0 s1 s2 s3 s4 r0 r1 r2 r3 r4 PA PB PC PD PE (PA / 2 ^ 26) (PA % 2 ^ 26)
      (mB / 2 ^ 26) (mB % 2 ^ 26) (mC / 2 ^ 26) (mC % 2 ^ 26) (mD / 2 ^ 26) (mD % 2 ^ 26) (mE / 2 ^ 26)
      (mE % 2 ^ 26) (fo / 2 ^ 26) (fo % 2 ^ 26) hPA.symm hPB.symm hPC.symm hPD.symm hPE.symm (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  · refine ⟨Nat.mod_lt _ (by decide), ?_, Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩
    show mB % 2 ^ 26 + fo / 2 ^ 26 < 2 ^ 27
    omega

/-- The `Multiplicand` conversions of `add_block` stay in range
(`0 .. 2^29 - 1`) for limbs in the bounds `addBlock_value` keeps. -/
theorem addBlock_ranges (acc inp f : Limbs) (ha : AccBound acc) (hi : Tight inp 25) (hf : Clamped f) :
    acc.l0 + inp.l0 < 2 ^ 29 ∧ acc.l1 + inp.l1 < 2 ^ 29 ∧ acc.l2 + inp.l2 < 2 ^ 29 ∧ acc.l3 + inp.l3 < 2 ^ 29 ∧
      acc.l4 + inp.l4 < 2 ^ 29 ∧ f.l1 * 5 < 2 ^ 29 ∧ f.l2 * 5 < 2 ^ 29 ∧ f.l3 * 5 < 2 ^ 29 ∧ f.l4 * 5 < 2 ^ 29 := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := ha
  obtain ⟨i0, i1, i2, i3, i4⟩ := hi
  obtain ⟨-, f1, f2, f3, f4⟩ := hf
  have g1 := and_le f1; have g2 := and_le f2; have g3 := and_le f3; have g4 := and_le f4
  have c1 : clampB ≤ 2 ^ 26 - 1 := by decide
  have c2 : clampC ≤ 2 ^ 26 - 1 := by decide
  have c3 : clampD ≤ 2 ^ 26 - 1 := by decide
  have c4 : clampE ≤ 2 ^ 26 - 1 := by decide
  omega

/-! ### The blocks of `absorb` -/

theorem blockLimbs_value (input : List Nat) (h : Octets input) (h1 : 1 ≤ input.length) (h16 : input.length ≤ 16) :
    (blockLimbs input false).value = leNum (input ++ [1]) ∧ Tight (blockLimbs input false) 25 := by
  rw [blockLimbs]
  by_cases e : input.length = 16
  · rw [if_pos (Or.inl e)]
    obtain ⟨v, t0, t1, t2, t3, t4⟩ := inputLimbs_value input h h16
    have m : (inputLimbs input).l4 &&& 0xFFFFFF = (inputLimbs input).l4 := by
      rw [show (0xFFFFFF : Nat) = 2 ^ 24 - 1 from rfl, mask_eq_mod, Nat.mod_eq_of_lt t4]
    simp only [m]
    rw [show marker = 2 ^ 24 from rfl, Nat.or_two_pow_eq_add_of_lt t4]
    refine ⟨?_, t0, t1, t2, t3, ?_⟩
    · rw [leNum_append, e, ← v, Limbs.value, Limbs.value]
      show _ + _ + _ + _ + ((inputLimbs input).l4 + 2 ^ 24) * 2 ^ 104 = _
      simp only [leNum]
      omega
    · show (inputLimbs input).l4 + 2 ^ 24 < 2 ^ 25
      omega
  · rw [if_neg (by simp [e])]
    have ho : Octets (input ++ [1]) := by
      intro b hb; rcases List.mem_append.mp hb with hb | hb
      · exact h b hb
      · rw [List.mem_singleton.mp hb]; decide
    obtain ⟨v, t0, t1, t2, t3, t4⟩ := inputLimbs_value (input ++ [1]) ho (by simp; omega)
    exact ⟨v, t0, t1, t2, t3, by omega⟩

/-- The relation the `absorb` loop keeps: the accumulator is the RFC
accumulator modulo `p`, in bounds. -/
def Rel (acc : Limbs) (a : Nat) : Prop := acc.value % p = a ∧ AccBound acc

theorem absorbLoop_eq (key data : List Nat) (hk : Octets key) (hd : Octets data) :
    ∀ (fuel j : Nat) (acc : Limbs) (a : Nat), j ≤ (data.length + 15) / 16 →
      (data.length + 15) / 16 - j < fuel → Rel acc a →
      Rel (absorbLoop (clampFactor key) data false fuel (min (16 * j) data.length) acc)
        ((List.range' j ((data.length + 15) / 16 - j)).foldl
          (fun a i => (clamp (leNum (key.take 16)) * (a + blockNum data i)) % p) a)
  | 0, _, _, _, _, hf, _ => by omega
  | fuel + 1, j, acc, a, hj, hf, ⟨hv, hb⟩ => by
    rw [absorbLoop]
    by_cases lt : min (16 * j) data.length < data.length
    · rw [if_pos lt]
      have jN : j < (data.length + 15) / 16 := by omega
      have through : (if data.length - min (16 * j) data.length > 16 then min (16 * j) data.length + 16
          else data.length) = min (16 * (j + 1)) data.length := by split <;> omega
      have input : (data.drop (min (16 * j) data.length)).take
          (min (16 * (j + 1)) data.length - min (16 * j) data.length) = (data.drop (16 * j)).take 16 := by
        rw [(by omega : min (16 * j) data.length = 16 * j)]
        apply List.ext_getElem
        · simp; omega
        intro i h1 h2; simp
      simp only [through, input]
      have hi : Octets ((data.drop (16 * j)).take 16) :=
        fun b hb => hd b (List.mem_of_mem_drop (List.mem_of_mem_take hb))
      obtain ⟨bv, bt⟩ := blockLimbs_value _ hi (by simp; omega) (by simp only [List.length_take]; omega)
      obtain ⟨⟨k, hk'⟩, ab⟩ := addBlock_value acc _ _ hb bt (clampFactor_clamped key)
      have rel : Rel (addBlock acc (blockLimbs ((data.drop (16 * j)).take 16) false) (clampFactor key))
          ((clamp (leNum (key.take 16)) * (a + blockNum data j)) % p) := by
        refine ⟨?_, ab⟩
        rw [bv, clampFactor_value key hk] at hk'
        rw [← hv, blockNum]
        have := congrArg (· % p) hk'
        simp only [Nat.add_mul_mod_self_left] at this
        rw [this, Nat.mul_comm _ (clamp _), Nat.mul_mod (clamp _) (acc.value % p + _), Nat.mod_add_mod, ← Nat.mul_mod]
      rw [(by omega : (data.length + 15) / 16 - j = ((data.length + 15) / 16 - (j + 1)) + 1), List.range'_succ,
        List.foldl_cons]
      exact absorbLoop_eq key data hk hd fuel (j + 1) _ _ (by omega) (by omega) rel
    · rw [if_neg lt, (by omega : (data.length + 15) / 16 - j = 0)]
      exact ⟨hv, hb⟩

theorem absorb_eq (key data : List Nat) (hk : Octets key) (hd : Octets data) :
    Rel (absorb zero (clampFactor key) data false)
      ((List.range ((data.length + 15) / 16)).foldl
        (fun a i => (clamp (leNum (key.take 16)) * (a + blockNum data i)) % p) 0) := by
  have := absorbLoop_eq key data hk hd (data.length + 1) 0 zero 0 (by omega) (by omega)
    ⟨by rw [Limbs.value]; decide, by rw [AccBound]; decide⟩
  rw [Nat.mul_zero, Nat.zero_min, Nat.sub_zero, ← List.range_eq_range'] at this
  exact this

/-! ### Full reduction: `canonical_limbs` -/

theorem carry_mod (x : Nat) : carry x = x / 2 ^ 26 % 2 ^ 38 := by
  rw [carry, show carryLast = 2 ^ 38 - 1 from rfl, mask_eq_mod, shr_eq_div]

theorem looseMask_eq (x : Nat) : x &&& looseMask = x % 2 ^ 27 := mask_eq_mod x 27

theorem choose_eq {o : Nat} (ho : o < 2 ^ 26) (r f : Nat) :
    choose o r f = if f % 2 = 1 then r % 2 ^ 26 else o := by
  rw [choose, Nat.and_one_is_mod, limbMask_eq]
  rcases Nat.mod_two_eq_zero_or_one f with h | h
  · rw [h, if_neg (by omega), Nat.mul_zero, Nat.and_zero, Nat.xor_zero]
  · rw [h, if_pos rfl, Nat.mul_one, limbMask_eq,
      Nat.mod_eq_of_lt (Nat.xor_lt_two_pow ho (mod_lt_pow _ _)), ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem cl {a b r q : Nat} (ha : a < 2 ^ 26) (hb : b ≤ 5) (e : a + b = r + q * 2 ^ 26) : q ≤ 1 := by omega

theorem cl27 {x r q : Nat} (hx : x < 2 ^ 27) (e : x = r + q * 2 ^ 26) : q ≤ 1 := by omega

theorem top_small {re qd1 rd qc1 rc qb r1 qa x0 qe ra x4 qd : Nat}
    (hd : rd < 2 ^ 26) (hc : rc < 2 ^ 26) (h1 : r1 < 2 ^ 26) (a0 : x0 < 2 ^ 26) (a4 : x4 < 2 ^ 26)
    (qdb : qd ≤ 1) (qeb : qe ≤ 1) (qd1b : qd1 ≤ 1) (qc1b : qc1 ≤ 1) (qbb : qb ≤ 1) (qab : qa ≤ 1)
    (ed1 : rd + qc1 = rd1 + qd1 * 2 ^ 26) (ec1 : rc + qb = rc1 + qc1 * 2 ^ 26) (eb : r1 + qa = rb + qb * 2 ^ 26)
    (ea : x0 + qe * 5 = ra + qa * 2 ^ 26) (ee : x4 + qd = re + qe * 2 ^ 26) (he : re < 2 ^ 26) :
    re + qd1 < 2 ^ 26 := by
  rcases Nat.lt_or_ge qd1 1 with h | h
  · omega
  · have : qc1 = 1 := by omega
    have : qb = 1 := by omega
    have : qa = 1 := by omega
    have : qe = 1 := by omega
    omega

theorem value_split {x0 x1 x2 x3 x4 r1 q1 rc qc rd qd re qe ra qa rb qb rc1 qc1 rd1 qd1 : Nat}
    (e1 : x1 = r1 + q1 * 2 ^ 26) (ec : x2 + q1 = rc + qc * 2 ^ 26) (ed : x3 + qc = rd + qd * 2 ^ 26)
    (ee : x4 + qd = re + qe * 2 ^ 26) (ea : x0 + qe * 5 = ra + qa * 2 ^ 26) (eb : r1 + qa = rb + qb * 2 ^ 26)
    (ec1 : rc + qb = rc1 + qc1 * 2 ^ 26) (ed1 : rd + qc1 = rd1 + qd1 * 2 ^ 26) :
    x0 + x1 * 2 ^ 26 + x2 * 2 ^ 52 + x3 * 2 ^ 78 + x4 * 2 ^ 104 =
      (ra + rb * 2 ^ 26 + rc1 * 2 ^ 52 + rd1 * 2 ^ 78 + (re + qd1) * 2 ^ 104) + (2 ^ 130 - 5) * qe := by
  omega

theorem plus5 {ra rb rc1 rd1 h4 sA tA sB tB sC tC sD tD sE tE : Nat}
    (eA : ra + 5 = sA + tA * 2 ^ 26) (eB : rb + tA = sB + tB * 2 ^ 26) (eC : rc1 + tB = sC + tC * 2 ^ 26)
    (eD : rd1 + tC = sD + tD * 2 ^ 26) (eE : h4 + tD = sE + tE * 2 ^ 26) :
    ra + rb * 2 ^ 26 + rc1 * 2 ^ 52 + rd1 * 2 ^ 78 + h4 * 2 ^ 104 + 5 =
      sA + sB * 2 ^ 26 + sC * 2 ^ 52 + sD * 2 ^ 78 + sE * 2 ^ 104 + tE * 2 ^ 130 := by
  omega

theorem limbs_lt {a b c d e : Nat} (ha : a < 2 ^ 26) (hb : b < 2 ^ 26) (hc : c < 2 ^ 26) (hd : d < 2 ^ 26)
    (he : e < 2 ^ 26) : a + b * 2 ^ 26 + c * 2 ^ 52 + d * 2 ^ 78 + e * 2 ^ 104 < 2 ^ 130 := by omega

/-- The final reduction modulo `p = 2^130 - 5`: `H < 2^130`, and adding
5 carries out of bit 130 exactly when `H ≥ p`. -/
theorem final_select {H S tE k V : Nat} (hH : H < 2 ^ 130) (hS : S < 2 ^ 130) (g : H + 5 = S + tE * 2 ^ 130)
    (hV : V = H + (2 ^ 130 - 5) * k) :
    tE ≤ 1 ∧ (tE = 1 → S = V % (2 ^ 130 - 5)) ∧ (tE = 0 → H = V % (2 ^ 130 - 5)) := by
  subst hV
  rw [Nat.add_mul_mod_self_left]
  refine ⟨by omega, fun t => ?_, fun t => ?_⟩
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]

theorem split26 (x : Nat) : x = x % 2 ^ 26 + x / 2 ^ 26 * 2 ^ 26 := (Nat.mod_add_div' x (2 ^ 26)).symm

theorem mod38 {q : Nat} (h : q ≤ 1) : q % 2 ^ 38 = q := Nat.mod_eq_of_lt (by omega)

/-- Name the remainder and quotient of `x` by `2^26`. -/
local macro "split26 " x:term " as " r:ident q:ident e:ident hr:ident : tactic => `(tactic| (
  have $e:ident := split26 $x
  have $hr:ident : $x % 2 ^ 26 < 2 ^ 26 := Nat.mod_lt _ (by decide)
  generalize $x / 2 ^ 26 = $q at *
  generalize $x % 2 ^ 26 = $r at *))

theorem canonical_value (acc : Limbs) (h : AccBound acc) :
    (canonical acc).value = acc.value % p ∧ Tight (canonical acc) 26 := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := h
  have hv : acc.value = acc.l0 + acc.l1 * 2 ^ 26 + acc.l2 * 2 ^ 52 + acc.l3 * 2 ^ 78 + acc.l4 * 2 ^ 104 := by
    rw [Limbs.value]
  rw [canonical, hv]
  simp only [limbMask_eq, looseMask_eq, carry_mod]
  rw [Nat.mod_eq_of_lt a0, Nat.mod_eq_of_lt a2, Nat.mod_eq_of_lt a3, Nat.mod_eq_of_lt a4, Nat.mod_eq_of_lt a1]
  rw [choose_eq (mod_lt_pow _ _), choose_eq (mod_lt_pow _ _), choose_eq (mod_lt_pow _ _),
    choose_eq (mod_lt_pow _ _)]
  generalize acc.l0 = x0 at *
  generalize acc.l2 = x2 at *
  generalize acc.l3 = x3 at *
  generalize acc.l4 = x4 at *
  generalize acc.l1 = x1 at *
  split26 x1 as r1 q1 e1 h1
  have q1b := cl27 a1 e1
  rw [mod38 q1b]
  split26 (x2 + q1) as rc qc ec hc
  have qcb := cl a2 (by omega) ec
  rw [mod38 qcb]
  split26 (x3 + qc) as rd qd ed hd
  have qdb := cl a3 (by omega) ed
  rw [mod38 qdb]
  split26 (x4 + qd) as re qe ee he
  have qeb := cl a4 (by omega) ee
  rw [mod38 qeb]
  split26 (x0 + qe * 5) as ra qa ea ha
  have qab := cl a0 (by omega) ea
  rw [mod38 qab]
  split26 (r1 + qa) as rb qb eb hb
  have qbb := cl h1 (by omega) eb
  rw [mod38 qbb]
  split26 (rc + qb) as rc1 qc1 ec1 hc1
  have qc1b := cl hc (by omega) ec1
  rw [mod38 qc1b]
  split26 (rd + qc1) as rd1 qd1 ed1 hd1
  have qd1b := cl hd (by omega) ed1
  rw [mod38 qd1b]
  have small := top_small hd hc h1 a0 a4 qdb qeb qd1b qc1b qbb qab ed1 ec1 eb ea ee he
  rw [choose_eq small]
  split26 (ra + 5) as sA tA eA hA
  have tAb := cl ha (by omega) eA
  rw [mod38 tAb]
  split26 (rb + tA) as sB tB eB hB
  have tBb := cl hb (by omega) eB
  rw [mod38 tBb]
  split26 (rc1 + tB) as sC tC eC hC
  have tCb := cl hc1 (by omega) eC
  rw [mod38 tCb]
  split26 (rd1 + tC) as sD tD eD hD
  have tDb := cl hd1 (by omega) eD
  rw [mod38 tDb]
  split26 (re + qd1 + tD) as sE tE eE hE
  have hV := value_split e1 ec ed ee ea eb ec1 ed1
  have g := plus5 eA eB eC eD eE
  obtain ⟨tEb, sel1, sel0⟩ := final_select (limbs_lt ha hb hc1 hd1 small) (limbs_lt hA hB hC hD hE) g hV
  rw [mod38 tEb, Nat.and_one_is_mod, Nat.mod_mod]
  unfold p
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp tEb with t | t
  · subst t
    simp only [Nat.zero_mod, Nat.zero_ne_one, if_false]
    exact ⟨by rw [Limbs.value]; exact sel0 rfl, ha, hb, hc1, hd1, small⟩
  · subst t
    simp only [Nat.one_mod, if_true]
    exact ⟨by rw [Limbs.value]; exact sel1 rfl, hA, hB, hC, hD, hE⟩

/-! ### The tag -/

theorem packs (w0 w1 w2 w3 w4 : Nat) (t0 : w0 < 2 ^ 26) (t1 : w1 < 2 ^ 26) (t2 : w2 < 2 ^ 26) (t3 : w3 < 2 ^ 26)
    (t4 : w4 < 2 ^ 26) :
    (w0 + w1 * 2 ^ 26) % 2 ^ 32 + (w1 / 2 ^ 6 + w2 * 2 ^ 20) % 2 ^ 32 * 2 ^ 32 +
      (w2 / 2 ^ 12 + w3 * 2 ^ 14) % 2 ^ 32 * 2 ^ 64 + (w3 / 2 ^ 18 + w4 * 2 ^ 8) % 2 ^ 32 * 2 ^ 96 =
    (w0 + w1 * 2 ^ 26 + w2 * 2 ^ 52 + w3 * 2 ^ 78 + w4 * 2 ^ 104) % 2 ^ 128 := by
  have d1 := Nat.mod_add_div w1 (2 ^ 6); have d2 := Nat.mod_add_div w2 (2 ^ 12)
  have d3 := Nat.mod_add_div w3 (2 ^ 18); have d4 := Nat.mod_add_div w4 (2 ^ 24)
  have m1 := Nat.mod_lt w1 (show 2 ^ 6 > 0 by decide); have m2 := Nat.mod_lt w2 (show 2 ^ 12 > 0 by decide)
  have m3 := Nat.mod_lt w3 (show 2 ^ 18 > 0 by decide); have m4 := Nat.mod_lt w4 (show 2 ^ 24 > 0 by decide)
  generalize w1 / 2 ^ 6 = b1 at *; generalize w1 % 2 ^ 6 = a1 at *
  generalize w2 / 2 ^ 12 = b2 at *; generalize w2 % 2 ^ 12 = a2 at *
  generalize w3 / 2 ^ 18 = b3 at *; generalize w3 % 2 ^ 18 = a3 at *
  generalize w4 / 2 ^ 24 = b4 at *; generalize w4 % 2 ^ 24 = a4 at *
  subst d1 d2 d3 d4
  have e0 : (w0 + (a1 + 2 ^ 6 * b1) * 2 ^ 26) % 2 ^ 32 = w0 + a1 * 2 ^ 26 := by
    rw [show w0 + (a1 + 2 ^ 6 * b1) * 2 ^ 26 = (w0 + a1 * 2 ^ 26) + b1 * 2 ^ 32 by grind,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have e1 : (b1 + (a2 + 2 ^ 12 * b2) * 2 ^ 20) % 2 ^ 32 = b1 + a2 * 2 ^ 20 := by
    rw [show b1 + (a2 + 2 ^ 12 * b2) * 2 ^ 20 = (b1 + a2 * 2 ^ 20) + b2 * 2 ^ 32 by grind,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have e2 : (b2 + (a3 + 2 ^ 18 * b3) * 2 ^ 14) % 2 ^ 32 = b2 + a3 * 2 ^ 14 := by
    rw [show b2 + (a3 + 2 ^ 18 * b3) * 2 ^ 14 = (b2 + a3 * 2 ^ 14) + b3 * 2 ^ 32 by grind,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have e3 : (b3 + (a4 + 2 ^ 24 * b4) * 2 ^ 8) % 2 ^ 32 = b3 + a4 * 2 ^ 8 := by
    rw [show b3 + (a4 + 2 ^ 24 * b4) * 2 ^ 8 = (b3 + a4 * 2 ^ 8) + b4 * 2 ^ 32 by grind,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  rw [e0, e1, e2, e3]
  rw [show w0 + (a1 + 2 ^ 6 * b1) * 2 ^ 26 + (a2 + 2 ^ 12 * b2) * 2 ^ 52 + (a3 + 2 ^ 18 * b3) * 2 ^ 78 +
      (a4 + 2 ^ 24 * b4) * 2 ^ 104 = (w0 + a1 * 2 ^ 26 + (b1 + a2 * 2 ^ 20) * 2 ^ 32 + (b2 + a3 * 2 ^ 14) * 2 ^ 64 +
      (b3 + a4 * 2 ^ 8) * 2 ^ 96) + b4 * 2 ^ 128 by grind, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

theorem chain (P0 P1 P2 P3 D0 D1 D2 D3 : Nat) (h0 : P0 < 2 ^ 32) (h1 : P1 < 2 ^ 32) (h2 : P2 < 2 ^ 32)
    (g0 : D0 < 2 ^ 32) (g1 : D1 < 2 ^ 32) (g2 : D2 < 2 ^ 32) :
    (P0 + D0 + 0) % 2 ^ 32 + (P1 + D1 + (P0 + D0 + 0) / 2 ^ 32 % 2) % 2 ^ 32 * 2 ^ 32 +
      (P2 + D2 + (P1 + D1 + (P0 + D0 + 0) / 2 ^ 32 % 2) / 2 ^ 32 % 2) % 2 ^ 32 * 2 ^ 64 +
      (P3 + D3 + (P2 + D2 + (P1 + D1 + (P0 + D0 + 0) / 2 ^ 32 % 2) / 2 ^ 32 % 2) / 2 ^ 32 % 2) % 2 ^ 32 * 2 ^ 96 =
      (P0 + P1 * 2 ^ 32 + P2 * 2 ^ 64 + P3 * 2 ^ 96 + (D0 + D1 * 2 ^ 32 + D2 * 2 ^ 64 + D3 * 2 ^ 96)) % 2 ^ 128 := by
  generalize hS0 : P0 + D0 + 0 = S0
  generalize hS1 : P1 + D1 + S0 / 2 ^ 32 % 2 = S1
  generalize hS2 : P2 + D2 + S1 / 2 ^ 32 % 2 = S2
  omega

theorem bytes16 (o0 o1 o2 o3 : Nat) (h0 : o0 < 2 ^ 32) (h1 : o1 < 2 ^ 32) (h2 : o2 < 2 ^ 32) (_h3 : o3 < 2 ^ 32) :
    [o0 % 256, o0 / 2 ^ 8 % 256, o0 / 2 ^ 16 % 256, o0 / 2 ^ 24 % 256,
     o1 % 256, o1 / 2 ^ 8 % 256, o1 / 2 ^ 16 % 256, o1 / 2 ^ 24 % 256,
     o2 % 256, o2 / 2 ^ 8 % 256, o2 / 2 ^ 16 % 256, o2 / 2 ^ 24 % 256,
     o3 % 256, o3 / 2 ^ 8 % 256, o3 / 2 ^ 16 % 256, o3 / 2 ^ 24 % 256] =
    leBytes16 (o0 + o1 * 2 ^ 32 + o2 * 2 ^ 64 + o3 * 2 ^ 96) := by
  unfold leBytes16
  simp only [List.range, List.range.loop, List.map, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem writeWordLe_eq (w : Nat) : writeWordLe w = [w % 256, w / 2 ^ 8 % 256, w / 2 ^ 16 % 256, w / 2 ^ 24 % 256] := by
  have m : ∀ x, x &&& 255 = x % 256 := fun x => mask_eq_mod x 8
  simp only [writeWordLe, List.range', List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, m,
    shr_eq_div, Nat.div_div_eq_div_mul]

theorem writeWordLe_mod (w : Nat) : writeWordLe w = writeWordLe (w % 2 ^ 32) := by
  rw [writeWordLe_eq, writeWordLe_eq]
  simp only [List.cons.injEq, and_true]
  omega

theorem leBytes16_mod (x : Nat) : leBytes16 x = leBytes16 (x % 2 ^ 128) := by
  unfold leBytes16
  apply List.map_congr_left
  intro i hi
  have hi : i < 16 := List.mem_range.mp hi
  have dv : 256 ^ i * 256 ∣ 2 ^ 128 := by
    rw [show (2 : Nat) ^ 128 = 256 ^ 16 from rfl, ← Nat.pow_succ]
    exact Nat.pow_dvd_pow 256 hi
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (x % 2 ^ 128), Nat.mod_mod_of_dvd _ dv]

theorem packOf_eq (w : Limbs) : packOf w =
    [packWord w.l0 w.l1 26 0, packWord w.l1 w.l2 20 6, packWord w.l2 w.l3 14 12, packWord w.l3 w.l4 8 18] := rfl

theorem packWord_eq {lo hi : Nat} (hl : lo < 2 ^ 26) (hh : hi < 2 ^ 26) (ls rs : Nat) (hs : ls + rs = 26) :
    packWord lo hi ls rs = (lo / 2 ^ rs + hi * 2 ^ ls) % 2 ^ 32 := by
  have lt : lo / 2 ^ rs < 2 ^ ls := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos rs), ← Nat.pow_add, hs]; exact hl
  rw [packWord, wordMask_eq, wordMask_eq, Nat.mod_eq_of_lt (by omega : hi < 2 ^ 32), shr_eq_div, shl_eq_mul,
    or_mul_eq_add _ lt]

theorem finalTag_eq (acc : Limbs) (h : AccBound acc) (pad : List Nat) (hp : Octets pad) (hl : pad.length = 16) :
    finalTag acc pad = leBytes16 (acc.value % p + leNum pad) := by
  obtain ⟨cv, t0, t1, t2, t3, t4⟩ := canonical_value acc h
  rw [finalTag, ← cv]
  generalize canonical acc = w at t0 t1 t2 t3 t4 ⊢
  rw [packOf_eq, packWord_eq t0 t1 26 0 rfl, packWord_eq t1 t2 20 6 rfl, packWord_eq t2 t3 14 12 rfl,
    packWord_eq t3 t4 8 18 rfl]
  simp only [tagLoop, List.range', List.foldl_cons, List.foldl_nil]
  simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul]
  have g0 : ∀ a b c d : Nat, [a, b, c, d].getD 0 0 = a := fun _ _ _ _ => rfl
  have g1 : ∀ a b c d : Nat, [a, b, c, d].getD 1 0 = b := fun _ _ _ _ => rfl
  have g2 : ∀ a b c d : Nat, [a, b, c, d].getD 2 0 = c := fun _ _ _ _ => rfl
  have g3 : ∀ a b c d : Nat, [a, b, c, d].getD 3 0 = d := fun _ _ _ _ => rfl
  rw [g0, g1, g2, g3, List.nil_append, Nat.pow_zero, Nat.div_one]
  have d0 := readWordLe_lt hp 0; have d1 := readWordLe_lt hp 4; have d2 := readWordLe_lt hp 8
  have d3 := readWordLe_lt hp 12
  rw [wordMask_eq, wordMask_eq, wordMask_eq, wordMask_eq, Nat.mod_eq_of_lt d0, Nat.mod_eq_of_lt d1,
    Nat.mod_eq_of_lt d2, Nat.mod_eq_of_lt d3]
  simp only [shr_eq_div, Nat.and_one_is_mod]
  have L := leNum_words pad (by omega)
  rw [← readWordLe_eq hp 0, ← readWordLe_eq hp 4, ← readWordLe_eq hp 8, ← readWordLe_eq hp 12] at L
  have V : w.value = w.l0 + w.l1 * 2 ^ 26 + w.l2 * 2 ^ 52 + w.l3 * 2 ^ 78 + w.l4 * 2 ^ 104 := by rw [Limbs.value]
  have pk := packs w.l0 w.l1 w.l2 w.l3 w.l4 t0 t1 t2 t3 t4
  rw [← V] at pk
  rw [leBytes16_mod, Nat.add_mod w.value (leNum pad), ← pk, L]
  generalize readWordLe pad 0 = D0 at *
  generalize readWordLe pad 4 = D1 at *
  generalize readWordLe pad 8 = D2 at *
  generalize readWordLe pad 12 = D3 at *
  have p0 := mod_lt_pow (w.l0 + w.l1 * 2 ^ 26) 32
  have p1 := mod_lt_pow (w.l1 / 2 ^ 6 + w.l2 * 2 ^ 20) 32
  have p2 := mod_lt_pow (w.l2 / 2 ^ 12 + w.l3 * 2 ^ 14) 32
  have p3 := mod_lt_pow (w.l3 / 2 ^ 18 + w.l4 * 2 ^ 8) 32
  generalize (w.l0 + w.l1 * 2 ^ 26) % 2 ^ 32 = P0 at *
  generalize (w.l1 / 2 ^ 6 + w.l2 * 2 ^ 20) % 2 ^ 32 = P1 at *
  generalize (w.l2 / 2 ^ 12 + w.l3 * 2 ^ 14) % 2 ^ 32 = P2 at *
  generalize (w.l3 / 2 ^ 18 + w.l4 * 2 ^ 8) % 2 ^ 32 = P3 at *
  have dl : (D0 + D1 * 2 ^ 32 + D2 * 2 ^ 64 + D3 * 2 ^ 96) % 2 ^ 128 = D0 + D1 * 2 ^ 32 + D2 * 2 ^ 64 + D3 * 2 ^ 96 :=
    Nat.mod_eq_of_lt (by omega)
  rw [dl, ← chain P0 P1 P2 P3 D0 D1 D2 D3 p0 p1 p2 d0 d1 d2, ← bytes16 _ _ _ _ (mod_lt_pow _ _)
    (mod_lt_pow _ _) (mod_lt_pow _ _) (mod_lt_pow _ _)]
  generalize P0 + D0 + 0 = S0
  generalize P1 + D1 + S0 / 2 ^ 32 % 2 = S1
  generalize P2 + D2 + S1 / 2 ^ 32 % 2 = S2
  generalize P3 + D3 + S2 / 2 ^ 32 % 2 = S3
  rw [writeWordLe_mod S0, writeWordLe_mod S1, writeWordLe_mod S2, writeWordLe_mod S3, writeWordLe_eq, writeWordLe_eq,
    writeWordLe_eq, writeWordLe_eq]
  rfl

/-- **Poly1305**: for a 32-octet key, `authenticate` is the RFC 8439
§2.5 MAC, for every message. -/
theorem authenticate_eq (key data : List Nat) (hk : Octets key) (hd : Octets data) (hl : key.length = 32) :
    authenticate key data = some (mac data key) := by
  obtain ⟨hv, hb⟩ := absorb_eq key data hk hd
  have hp : Octets (key.drop 16) := fun b hb => hk b (List.mem_of_mem_drop hb)
  rw [authenticate, if_neg (by omega), finalTag_eq _ hb _ hp (by simp; omega), hv, mac]
  have : (key.drop 16).take 16 = key.drop 16 := List.take_of_length_le (by simp; omega)
  rw [this]

theorem authenticate_wrong_key (key data : List Nat) (hl : key.length ≠ 32) : authenticate key data = none := by
  rw [authenticate, if_pos hl]

end NetCrypto.Poly1305Impl