import NetCrypto.ChachaSpec
import NetCrypto.WordLemmas

/-!
The Brava ChaCha20 (`ChaChaCore.chacha_block`, `quarter_round`,
`add_word`, `rotate`; `NetChacha20.keystream_block`, `xor_stream`,
`read_word_le`, `write_word_le`) as Lean models, and the proofs that they
compute the RFC 8439 model of `ChachaSpec.lean`.

`state[i]` (1-based) is `get1 s i`; `state[i] = v` is `put1 s i v`.

Main theorems: `chachaBlock_eq`, `keystreamBlock_eq`, `xorStream_eq`,
`xorStream_overflow`.
-/
namespace NetCrypto.ChachaImpl
open NetCrypto.ChachaSpec NetCrypto.WordLemmas

/-! ### The Brava functions -/

/-- `WORD_MASK = Word64(Word32'last)`. -/
def wordMask : Nat := 4294967295

def get1 (s : List Nat) (i : Nat) : Nat := s.getD (i - 1) 0
def put1 (s : List Nat) (i v : Nat) : List Nat := s.set (i - 1) v

/-- `add_word`. -/
def addWord (a b : Nat) : Nat := (a + b) &&& wordMask
/-- `rotate`. -/
def rotate (word by_ : Nat) : Nat := ((word <<< by_) ||| (word >>> (32 - by_))) &&& wordMask

/-- `quarter_round` (rotations 16, 12, 8, 7). -/
def quarterRoundI (s : List Nat) (ia ib ic id : Nat) : List Nat :=
  let s := put1 s ia (addWord (get1 s ia) (get1 s ib))
  let s := put1 s id (rotate (get1 s id ^^^ get1 s ia) 16)
  let s := put1 s ic (addWord (get1 s ic) (get1 s id))
  let s := put1 s ib (rotate (get1 s ib ^^^ get1 s ic) 12)
  let s := put1 s ia (addWord (get1 s ia) (get1 s ib))
  let s := put1 s id (rotate (get1 s id ^^^ get1 s ia) 8)
  let s := put1 s ic (addWord (get1 s ic) (get1 s id))
  put1 s ib (rotate (get1 s ib ^^^ get1 s ic) 7)

/-- The body of `for _ in 1..rounds` in `chacha_block`. -/
def doubleRoundI (s : List Nat) : List Nat :=
  let s := quarterRoundI s 1 5 9 13
  let s := quarterRoundI s 2 6 10 14
  let s := quarterRoundI s 3 7 11 15
  let s := quarterRoundI s 4 8 12 16
  let s := quarterRoundI s 1 6 11 16
  let s := quarterRoundI s 2 7 12 13
  let s := quarterRoundI s 3 8 9 14
  quarterRoundI s 4 5 10 15

/-- `chacha_block`. -/
def chachaBlock (initial : List Nat) (rounds : Nat) : List Nat :=
  let s := (List.range' 1 rounds).foldl (fun s _ => doubleRoundI s) initial
  (List.range' 1 16).foldl (fun s i => put1 s i (addWord (get1 s i) (get1 initial i))) s

/-- `NetChacha20.read_word_le`. -/
def readWordLe (bytes : List Nat) (skip : Nat) : Nat :=
  get1 bytes (skip + 1) ||| ((get1 bytes (skip + 2) <<< 8) |||
    ((get1 bytes (skip + 3) <<< (8 * 2)) ||| (get1 bytes (skip + 4) <<< (8 * 3))))

/-- `NetChacha20.write_word_le`. -/
def writeWordLe (v : Nat) : List Nat :=
  [v &&& 255, (v >>> 8) &&& 255, (v >>> (8 * 2)) &&& 255, (v >>> (8 * 3)) &&& 255]

/-- The state of `keystream_block`. -/
def stateOf (material nonce : List Nat) (counter : Nat) : List Nat :=
  [0x61707865, 0x3320646E, 0x79622D32, 0x6B206574,
   readWordLe material 0, readWordLe material 4, readWordLe material (4 * 2), readWordLe material (4 * 3),
   readWordLe material (4 * 4), readWordLe material (4 * 5), readWordLe material (4 * 6),
   readWordLe material (4 * 7), counter, readWordLe nonce 0, readWordLe nonce 4, readWordLe nonce (4 * 2)]

/-- `keystream_block`. -/
def keystreamBlock (material nonce : List Nat) (counter : Nat) : Option (List Nat) :=
  if nonce.length ≠ 12 then none
  else if material.length ≠ 32 then none
  else some ((chachaBlock (stateOf material nonce counter) 10).foldl (fun out w => out ++ writeWordLe w) [])

/-- The inner loop `for i in 1..through - used` of `xor_stream`:
`none` where `get` finds no octet. -/
def xorPiece (message keystream : List Nat) (used : Nat) : List Nat → List Nat → Option (List Nat)
  | [], out => some out
  | i :: is, out =>
    match message[used + i - 1]?, keystream[i - 1]? with
    | some octet, some pad => xorPiece message keystream used is (out ++ [octet ^^^ pad])
    | _, _ => none

/-- The `while used < count(message)` loop of `xor_stream`; `fuel`
bounds the iterations (each one consumes at least one octet). -/
def xorLoop (key nonce message : List Nat) : Nat → Nat → Nat → List Nat → Option (List Nat)
  | 0, _, used, out => if used < message.length then none else some out
  | fuel + 1, counter, used, out =>
    if used < message.length then
      let through := if message.length - used > 64 then used + 64 else message.length
      match keystreamBlock key nonce counter with
      | none => none
      | some ks =>
        if ks.length < through - used then none
        else
          match xorPiece message ks used (List.range' 1 (through - used)) out with
          | none => none
          | some out =>
            if through < message.length then
              if counter = 4294967295 then none
              else xorLoop key nonce message fuel (counter + 1) through out
            else some out
    else some out

/-- `xor_stream`. -/
def xorStream (key nonce : List Nat) (initialCounter : Nat) (message : List Nat) : Option (List Nat) :=
  if nonce.length ≠ 12 then none
  else xorLoop key nonce message (message.length + 1) initialCounter 0 []

/-! ### Words -/

def W32 (s : List Nat) : Prop := ∀ w ∈ s, w < 2 ^ 32

theorem add_lt (a b : Nat) : add a b < 2 ^ 32 := Nat.mod_lt _ (by decide)

theorem rotl_lt (n : Nat) {x : Nat} (hx : x < 2 ^ 32) : rotl n x < 2 ^ 32 := by
  apply Nat.or_lt_two_pow (Nat.mod_lt _ (by decide))
  rw [shr_eq_div]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx

theorem addWord_eq (a b : Nat) : addWord a b = add a b := mask_eq_mod (a + b) 32

theorem rotate_eq {x : Nat} (hx : x < 2 ^ 32) {n : Nat} (hn : n ≤ 32) : rotate x n = rotl n x := by
  unfold rotate rotl
  have m := mask_eq_mod (x <<< n ||| x >>> (32 - n)) 32
  rw [show (2 : Nat) ^ 32 - 1 = wordMask from rfl] at m
  rw [m, Nat.or_mod_two_pow]
  congr 1
  apply Nat.mod_eq_of_lt
  rw [shr_eq_div]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx

/-- Discharges `x < 2 ^ 32` for words built by `add`, `rotl` and `^^^`
from words with such hypotheses. -/
macro "word32" : tactic =>
  `(tactic| repeat (first | assumption | decide | exact add_lt _ _ | apply rotl_lt | apply Nat.xor_lt_two_pow))

theorem quarterRound_lt {a b c d : Nat} (hb : b < 2 ^ 32) (hc : c < 2 ^ 32) (hd : d < 2 ^ 32) :
    let r := quarterRound a b c d
    r.1 < 2 ^ 32 ∧ r.2.1 < 2 ^ 32 ∧ r.2.2.1 < 2 ^ 32 ∧ r.2.2.2 < 2 ^ 32 := by
  simp only [quarterRound]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> word32

theorem getD_lt {s : List Nat} (h : W32 s) (i : Nat) : s.getD i 0 < 2 ^ 32 := by
  rw [List.getD_eq_getElem?_getD]
  cases e : s[i]? with
  | none => simp
  | some w => exact h w (List.mem_of_getElem? e)

theorem set_w32 {s : List Nat} (h : W32 s) (i : Nat) {v : Nat} (hv : v < 2 ^ 32) : W32 (s.set i v) := by
  intro w hw
  rcases List.mem_or_eq_of_mem_set hw with h' | h'
  · exact h w h'
  · rw [h']; exact hv

theorem qround_w32 {s : List Nat} (h : W32 s) (x y z w : Nat) : W32 (qround s x y z w) := by
  have q := quarterRound_lt (a := s.getD x 0) (getD_lt h y) (getD_lt h z) (getD_lt h w)
  simp only at q
  exact set_w32 (set_w32 (set_w32 (set_w32 h _ (add_lt _ _)) _ q.2.1) _ q.2.2.1) _ q.2.2.2

theorem qround_length (s : List Nat) (x y z w : Nat) : (qround s x y z w).length = s.length := by
  simp [qround]

/-! ### Quarter and double rounds -/

theorem quarterRoundI_eq (s : List Nat) (hl : s.length = 16) (h : W32 s) (x y z w : Nat)
    (hq : (x, y, z, w) ∈ [(0, 4, 8, 12), (1, 5, 9, 13), (2, 6, 10, 14), (3, 7, 11, 15),
                          (0, 5, 10, 15), (1, 6, 11, 12), (2, 7, 8, 13), (3, 4, 9, 14)]) :
    quarterRoundI s (x + 1) (y + 1) (z + 1) (w + 1) = qround s x y z w := by
  match s, hl with
  | [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15], _ =>
    have b : ∀ i, i < 16 → [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15].getD i 0 < 2 ^ 32 :=
      fun i _ => getD_lt h i
    have h0 := b 0 (by decide); have h1 := b 1 (by decide); have h2 := b 2 (by decide)
    have h3 := b 3 (by decide); have h4 := b 4 (by decide); have h5 := b 5 (by decide)
    have h6 := b 6 (by decide); have h7 := b 7 (by decide); have h8 := b 8 (by decide)
    have h9 := b 9 (by decide); have h10 := b 10 (by decide); have h11 := b 11 (by decide)
    have h12 := b 12 (by decide); have h13 := b 13 (by decide); have h14 := b 14 (by decide)
    have h15 := b 15 (by decide)
    simp only [List.getD_cons_succ, List.getD_cons_zero] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hq
    rcases hq with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
    · simp only [quarterRoundI, qround, quarterRound, put1, get1, List.getD_cons_succ, List.getD_cons_zero,
        List.set_cons_succ, List.set_cons_zero, Nat.add_sub_cancel, addWord_eq]
      simp (disch := word32) only [rotate_eq]

theorem qstep (s : List Nat) (hl : s.length = 16) (h : W32 s) (x y z w : Nat)
    (hq : (x, y, z, w) ∈ [(0, 4, 8, 12), (1, 5, 9, 13), (2, 6, 10, 14), (3, 7, 11, 15),
                          (0, 5, 10, 15), (1, 6, 11, 12), (2, 7, 8, 13), (3, 4, 9, 14)]) :
    quarterRoundI s (x + 1) (y + 1) (z + 1) (w + 1) = qround s x y z w ∧
      (qround s x y z w).length = 16 ∧ W32 (qround s x y z w) :=
  ⟨quarterRoundI_eq s hl h x y z w hq, by rw [qround_length, hl], qround_w32 h x y z w⟩

theorem doubleRoundI_eq (s : List Nat) (hl : s.length = 16) (h : W32 s) : doubleRoundI s = innerBlock s := by
  simp only [doubleRoundI, innerBlock]
  obtain ⟨e, hl, h⟩ := qstep s hl h 0 4 8 12 (by decide)
  rw [(rfl : (4 : Nat) = 3 + 1), (rfl : (8 : Nat) = 7 + 1), (rfl : (12 : Nat) = 11 + 1)] at e
  simp only [Nat.reduceAdd] at e
  rw [e]; generalize qround s 0 4 8 12 = s at hl h ⊢
  obtain ⟨e, hl, h⟩ := qstep s hl h 1 5 9 13 (by decide); rw [e]; generalize qround s 1 5 9 13 = s at hl h ⊢
  obtain ⟨e, hl, h⟩ := qstep s hl h 2 6 10 14 (by decide); rw [e]; generalize qround s 2 6 10 14 = s at hl h ⊢
  obtain ⟨e, hl, h⟩ := qstep s hl h 3 7 11 15 (by decide); rw [e]; generalize qround s 3 7 11 15 = s at hl h ⊢
  obtain ⟨e, hl, h⟩ := qstep s hl h 0 5 10 15 (by decide); rw [e]; generalize qround s 0 5 10 15 = s at hl h ⊢
  obtain ⟨e, hl, h⟩ := qstep s hl h 1 6 11 12 (by decide); rw [e]; generalize qround s 1 6 11 12 = s at hl h ⊢
  obtain ⟨e, hl, h⟩ := qstep s hl h 2 7 8 13 (by decide); rw [e]; generalize qround s 2 7 8 13 = s at hl h ⊢
  obtain ⟨e, hl, h⟩ := qstep s hl h 3 4 9 14 (by decide); rw [e]

theorem innerBlock_w32 {s : List Nat} (h : W32 s) : W32 (innerBlock s) := by
  simp only [innerBlock]
  repeat apply qround_w32
  exact h

theorem innerBlock_length (s : List Nat) : (innerBlock s).length = s.length := by
  simp [innerBlock, qround_length]

theorem rounds_eq : ∀ (k start : Nat) (s : List Nat), s.length = 16 → W32 s →
    (List.range' start k).foldl (fun s _ => doubleRoundI s) s = innerBlocks k s
  | 0, _, _, _, _ => rfl
  | k + 1, start, s, hl, h => by
    rw [List.range'_succ, List.foldl_cons, doubleRoundI_eq s hl h, innerBlocks]
    exact rounds_eq k (start + 1) _ (by rw [innerBlock_length, hl]) (innerBlock_w32 h)

theorem innerBlocks_length : ∀ (k : Nat) (s : List Nat), (innerBlocks k s).length = s.length
  | 0, _ => rfl
  | k + 1, s => by rw [innerBlocks, innerBlocks_length k, innerBlock_length]

/-- **`chacha_block` with ten double rounds is the RFC 8439 block
function before serialization**: the rounds, then the initial state
added word by word. -/
theorem chachaBlock_eq (initial : List Nat) (hl : initial.length = 16) (h : W32 initial) :
    chachaBlock initial 10 = List.zipWith add (innerBlocks 10 initial) initial := by
  unfold chachaBlock
  rw [rounds_eq 10 1 initial hl h]
  have l := innerBlocks_length 10 initial
  rw [hl] at l
  generalize innerBlocks 10 initial = s at l
  match s, l, initial, hl with
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _ =>
    simp [List.range', put1, get1, addWord_eq]

/-! ### Serialization and the key stream block -/

theorem writeWordLe_eq (v : Nat) : writeWordLe v = octets32 v := by
  have m : ∀ x : Nat, x &&& 255 = x % 256 := fun x => mask_eq_mod x 8
  simp only [writeWordLe, octets32, m, shr_eq_div]

theorem foldl_write : ∀ (ws acc : List Nat),
    ws.foldl (fun out w => out ++ writeWordLe w) acc = acc ++ ws.flatMap octets32
  | [], acc => by simp
  | w :: ws, acc => by rw [List.foldl_cons, foldl_write ws, writeWordLe_eq]; simp

theorem le4 {b0 b1 b2 b3 : Nat} (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256) :
    b0 ||| ((b1 <<< 8) ||| ((b2 <<< (8 * 2)) ||| (b3 <<< (8 * 3)))) =
      b0 + b1 * 2 ^ 8 + b2 * 2 ^ 16 + b3 * 2 ^ 24 := by
  simp only [shl_eq_mul]
  rw [or_mul_eq_add (k := 24) b3 (by simp; omega)]
  rw [show b2 * 2 ^ (8 * 2) + b3 * 2 ^ 24 = (b2 + b3 * 2 ^ 8) * 2 ^ 16 by simp; omega]
  rw [or_mul_eq_add (k := 16) _ (show b1 * 2 ^ 8 < 2 ^ 16 by omega)]
  rw [show b1 * 2 ^ 8 + (b2 + b3 * 2 ^ 8) * 2 ^ 16 = (b1 + b2 * 2 ^ 8 + b3 * 2 ^ 16) * 2 ^ 8 by omega]
  rw [or_mul_eq_add (k := 8) _ (by omega)]
  omega

def Octets (xs : List Nat) : Prop := ∀ b ∈ xs, b < 256

theorem getD_octet {xs : List Nat} (h : Octets xs) (i : Nat) : xs.getD i 0 < 256 := by
  rw [List.getD_eq_getElem?_getD]
  cases e : xs[i]? with
  | none => simp
  | some w => exact h w (List.mem_of_getElem? e)

theorem readWordLe_eq {bytes : List Nat} (h : Octets bytes) (skip : Nat) :
    readWordLe bytes skip = le32 bytes skip := by
  unfold readWordLe le32 get1
  simp only [Nat.add_sub_cancel]
  rw [le4 (getD_octet h _) (getD_octet h _) (getD_octet h _) (getD_octet h _)]
  rw [(by omega : skip + 2 - 1 = skip + 1), (by omega : skip + 3 - 1 = skip + 2),
    (by omega : skip + 4 - 1 = skip + 3)]

theorem le32_lt {bytes : List Nat} (h : Octets bytes) (i : Nat) : le32 bytes i < 2 ^ 32 := by
  have := getD_octet h i; have := getD_octet h (i + 1); have := getD_octet h (i + 2)
  have := getD_octet h (i + 3)
  unfold le32; omega

theorem stateOf_eq {key nonce : List Nat} (hk : Octets key) (hn : Octets nonce) (counter : Nat) :
    stateOf key nonce counter = initialState key counter nonce := by
  simp only [stateOf, initialState, readWordLe_eq hk, readWordLe_eq hn]
  rfl

/-- **`keystream_block` is `chacha20_block`** for a 32-octet key, a
12-octet nonce and a 32-bit counter. -/
theorem keystreamBlock_eq (key nonce : List Nat) (hk : Octets key) (hn : Octets nonce)
    (lk : key.length = 32) (ln : nonce.length = 12) (counter : Nat) (hc : counter < 2 ^ 32) :
    keystreamBlock key nonce counter = some (block key counter nonce) := by
  unfold keystreamBlock block
  rw [if_neg (by omega), if_neg (by omega), stateOf_eq hk hn]
  have hl : (initialState key counter nonce).length = 16 := by simp [initialState]
  have hw : W32 (initialState key counter nonce) := by
    intro w hw
    simp only [initialState, List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
      List.not_mem_nil, or_false] at hw
    rcases hw with ((hw | ⟨i, _, rfl⟩) | hw) | ⟨i, _, rfl⟩
    · rcases hw with rfl | rfl | rfl | rfl <;> decide
    · exact le32_lt hk _
    · rw [hw]; exact hc
    · exact le32_lt hn _
  rw [chachaBlock_eq _ hl hw, foldl_write, List.nil_append]

theorem octets32_octets (x : Nat) : Octets (octets32 x) := by
  intro b hb
  simp only [octets32, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl <;> exact Nat.mod_lt _ (by decide)

theorem block_length (key nonce : List Nat) (counter : Nat) : (block key counter nonce).length = 64 := by
  simp only [block]
  have : (innerBlocks 10 (initialState key counter nonce)).length = 16 := by
    rw [innerBlocks_length]; simp [initialState]
  generalize innerBlocks 10 (initialState key counter nonce) = s at this
  have l : (initialState key counter nonce).length = 16 := by simp [initialState]
  generalize initialState key counter nonce = t at l
  match s, this, t, l with
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _ =>
    simp [octets32]

/-! ### The stream -/

/-- The first piece and the rest of the RFC encryption. -/
theorem encrypt_cons (key nonce : List Nat) (counter : Nat) (m : List Nat) (h : 0 < m.length) :
    encrypt key counter nonce m =
      List.zipWith (· ^^^ ·) (m.take 64) (block key counter nonce) ++ encrypt key (counter + 1) nonce (m.drop 64) := by
  unfold encrypt
  rw [show (m.length + 63) / 64 = ((m.drop 64).length + 63) / 64 + 1 by simp; omega, List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map, List.flatten_cons, Nat.mul_zero, List.drop_zero, Nat.add_zero]
  congr 2
  apply List.map_congr_left
  intro j _
  simp only [Function.comp, List.drop_drop]
  rw [show 64 * (j + 1) = 64 + 64 * j by omega, show counter + (j + 1) = counter + 1 + j by omega]

theorem encrypt_nil (key nonce : List Nat) (counter : Nat) : encrypt key counter nonce [] = [] := rfl

theorem xorPiece_eq (message ks : List Nat) (used : Nat) :
    ∀ (n s : Nat) (out : List Nat), 1 ≤ s → used + s + n ≤ message.length + 1 → s + n ≤ ks.length + 1 →
      xorPiece message ks used (List.range' s n) out =
        some (out ++ (List.range' s n).map fun i => message.getD (used + i - 1) 0 ^^^ ks.getD (i - 1) 0)
  | 0, _, out, _, _, _ => by simp [xorPiece]
  | n + 1, s, out, h1, h2, h3 => by
    rw [List.range'_succ, xorPiece]
    rw [List.getElem?_eq_getElem (by omega : used + s - 1 < message.length),
      List.getElem?_eq_getElem (by omega : s - 1 < ks.length)]
    simp only
    rw [xorPiece_eq message ks used n (s + 1) _ (by omega) (by omega) (by omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : used + s - 1 < message.length),
      List.getElem?_eq_getElem (by omega : s - 1 < ks.length)]

theorem piece_eq (message ks : List Nat) (used k : Nat) (hk : k ≤ 64) (hks : ks.length = 64)
    (hu : used + k ≤ message.length) (hlast : k = 64 ∨ used + k = message.length) :
    (List.range' 1 k).map (fun i => message.getD (used + i - 1) 0 ^^^ ks.getD (i - 1) 0) =
      List.zipWith (· ^^^ ·) ((message.drop used).take 64) ks := by
  apply List.ext_getElem
  · simp; omega
  intro i h1 h2
  simp only [List.length_map, List.length_range'] at h1
  simp only [List.getElem_map, List.getElem_range', List.getElem_zipWith, List.getElem_take, List.getElem_drop,
    List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by omega : used + (1 + 1 * i) - 1 < message.length),
    List.getElem?_eq_getElem (by omega : 1 + 1 * i - 1 < ks.length)]
  simp only [Option.getD_some]
  congr 2 <;> omega

theorem xorLoop_eq (key nonce message : List Nat) (hk : Octets key) (hn : Octets nonce)
    (lk : key.length = 32) (ln : nonce.length = 12) :
    ∀ (fuel counter used : Nat) (out : List Nat), used ≤ message.length → counter < 2 ^ 32 →
      (message.length - used + 63) / 64 < fuel →
      xorLoop key nonce message fuel counter used out =
        if counter + (message.length - used + 63) / 64 ≤ 2 ^ 32 then
          some (out ++ encrypt key counter nonce (message.drop used))
        else none
  | 0, _, _, _, _, _, hf => by omega
  | fuel + 1, counter, used, out, hu, hc, hf => by
    unfold xorLoop
    by_cases hlt : used < message.length
    · rw [if_pos hlt, keystreamBlock_eq key nonce hk hn lk ln counter hc]
      simp only
      have hb := block_length key nonce counter
      rw [if_neg (by split <;> omega)]
      have hp := xorPiece_eq message (block key counter nonce) used
        ((if message.length - used > 64 then used + 64 else message.length) - used) 1 out (by omega)
        (by split <;> omega) (by split <;> omega)
      rw [hp]
      simp only
      rw [piece_eq message _ used _ (by split <;> omega) hb (by split <;> omega) (by split <;> omega)]
      rw [encrypt_cons key nonce counter _ (by simp; omega), List.drop_drop]
      by_cases big : message.length - used > 64
      · rw [if_pos big, if_pos (by omega)]
        by_cases top : counter = 4294967295
        · rw [if_pos top, if_neg (by omega)]
        · rw [if_neg top, xorLoop_eq key nonce message hk hn lk ln fuel (counter + 1) (used + 64) _
            (by omega) (by omega) (by omega)]
          rw [show (message.length - used + 63) / 64 = (message.length - (used + 64) + 63) / 64 + 1 by omega]
          by_cases fit : counter + 1 + (message.length - (used + 64) + 63) / 64 ≤ 2 ^ 32
          · rw [if_pos fit, if_pos (by omega)]; simp
          · rw [if_neg fit, if_neg (by omega)]
      · rw [if_neg big, if_neg (by omega), if_pos (by omega)]
        have : message.drop (used + 64) = [] := by simp; omega
        rw [this, encrypt_nil]; simp
    · rw [if_neg hlt, if_pos (by omega)]
      have : message.drop used = [] := by simp; omega
      rw [this, encrypt_nil]; simp

/-- **`xor_stream` is RFC 8439 ChaCha20 encryption** whenever the 32-bit
block counter covers the message; otherwise it returns `NONE` (it never
wraps the counter). -/
theorem xorStream_eq (key nonce : List Nat) (hk : Octets key) (hn : Octets nonce)
    (lk : key.length = 32) (ln : nonce.length = 12) (counter : Nat) (hc : counter < 2 ^ 32)
    (message : List Nat) :
    xorStream key nonce counter message =
      if counterFits counter message then some (encrypt key counter nonce message) else none := by
  unfold xorStream counterFits
  rw [if_neg (by omega), xorLoop_eq key nonce message hk hn lk ln _ counter 0 [] (by omega) hc (by omega)]
  simp

theorem xorStream_wrong_nonce (key nonce : List Nat) (ln : nonce.length ≠ 12) (counter : Nat)
    (message : List Nat) : xorStream key nonce counter message = none := by
  unfold xorStream; rw [if_pos ln]

end NetCrypto.ChachaImpl
