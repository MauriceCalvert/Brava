import NetCrypto.MontgomeryRing
import NetCrypto.P256Encode

/-!
The octet side of `NetMontgomery` at any width.

* `decodeWords_value`: `decode_words(bytes, width)` is the big-endian
  value of `bytes`, as `width` limbs, when `bytes` has at most `4 width`
  octets (`bytesValue_lt` bounds it).
* `bytesValue_eq_beval`: the big-endian fold of `P256Scalar` is
  `P256Encode.beval`.
* `bytesValue_ge`: octets that start with a non-zero octet are at least
  `256^(length - 1)`.
-/
namespace NetCrypto.MontgomeryBytes

open NetCrypto.P256Words NetCrypto.P256Domain NetCrypto.P256Scalar NetCrypto.P256Encode

local notation "radix" => (4294967296 : Nat)

/-- Octet `k` counted from the end, zero past the start. -/
def fromEnd (bytes : List Nat) (k : Nat) : Nat := bytes.reverse.getD k 0

theorem fromEnd_eq (bytes : List Nat) (k : Nat) (h : k < bytes.length) :
    bytes.getD (bytes.length - k - 1) 0 = fromEnd bytes k := by
  unfold fromEnd
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_reverse h,
    show bytes.length - k - 1 = bytes.length - 1 - k by omega]

theorem fromEnd_out (bytes : List Nat) (k : Nat) (h : bytes.length ≤ k) : fromEnd bytes k = 0 := by
  unfold fromEnd
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
  rfl

theorem fromEnd_lt (bytes : List Nat) (octets : ∀ b ∈ bytes, b < 256) (k : Nat) : fromEnd bytes k < 256 := by
  unfold fromEnd
  rw [List.getD_eq_getElem?_getD]
  cases h : bytes.reverse[k]? with
  | none => simp
  | some b =>
    simp only [Option.getD_some]
    exact octets b (List.mem_reverse.mp (List.mem_of_getElem? h))

/-- Little-endian value of the first `n` octets from the end. -/
def lowSum (bytes : List Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => lowSum bytes n + 256 ^ n * fromEnd bytes n

/-- One step of the limb fold: an octet below 256 placed above a word
below `2^(8 j)` is a sum. -/
theorem or_shift (word a j : Nat) (hw : word < 2 ^ (8 * j)) :
    word ||| (a <<< (8 * j)) = word + a * 2 ^ (8 * j) := by
  rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt hw, Nat.shiftLeft_eq]
  omega

/-- The limb that `decode_words` builds at index `i`. -/
def limbAt (bytes : List Nat) (i : Nat) : Nat :=
  (List.range 4).foldl (fun word j =>
    if i * 4 + j < bytes.length then word ||| (bytes.getD (bytes.length - (i * 4 + j) - 1) 0 <<< (8 * j))
    else word) 0

theorem limbAt_value (bytes : List Nat) (octets : ∀ b ∈ bytes, b < 256) (i : Nat) :
    limbAt bytes i = fromEnd bytes (4 * i) + 256 * fromEnd bytes (4 * i + 1) +
      65536 * fromEnd bytes (4 * i + 2) + 16777216 * fromEnd bytes (4 * i + 3) := by
  -- each step adds `fromEnd (4 i + j) * 2^(8 j)`, also past the start (it is zero there)
  have step : ∀ (word j : Nat), word < 2 ^ (8 * j) →
      (if i * 4 + j < bytes.length then word ||| (bytes.getD (bytes.length - (i * 4 + j) - 1) 0 <<< (8 * j))
        else word) = word + fromEnd bytes (4 * i + j) * 2 ^ (8 * j) := by
    intro word j hw
    split
    · rename_i h
      rw [fromEnd_eq bytes _ h, or_shift _ _ _ hw, show i * 4 + j = 4 * i + j by omega]
    · rename_i h
      rw [fromEnd_out bytes _ (by omega)]; simp
  have b0 := fromEnd_lt bytes octets (4 * i)
  have b1 := fromEnd_lt bytes octets (4 * i + 1)
  have b2 := fromEnd_lt bytes octets (4 * i + 2)
  have b3 := fromEnd_lt bytes octets (4 * i + 3)
  unfold limbAt
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  simp only [List.foldl_cons, List.foldl_nil]
  rw [step 0 0 (by decide)]
  rw [step _ 1 (by simp; omega)]
  rw [step _ 2 (by simp; omega)]
  rw [step _ 3 (by simp; omega)]
  simp
  omega

theorem limbAt_lt (bytes : List Nat) (octets : ∀ b ∈ bytes, b < 256) (i : Nat) : limbAt bytes i < radix := by
  rw [limbAt_value bytes octets]
  have b0 := fromEnd_lt bytes octets (4 * i)
  have b1 := fromEnd_lt bytes octets (4 * i + 1)
  have b2 := fromEnd_lt bytes octets (4 * i + 2)
  have b3 := fromEnd_lt bytes octets (4 * i + 3)
  omega

theorem decodeWords_eq (bytes : List Nat) (width : Nat) :
    decodeWords bytes width = (List.range width).map (limbAt bytes) := rfl

theorem decodeWords_succ (bytes : List Nat) (width : Nat) :
    decodeWords bytes (width + 1) = decodeWords bytes width ++ [limbAt bytes width] := by
  rw [decodeWords_eq, decodeWords_eq, List.range_succ, List.map_append]; rfl

theorem decodeWords_length (bytes : List Nat) (width : Nat) : (decodeWords bytes width).length = width := by
  simp [decodeWords_eq]

theorem decodeWords_limbs (bytes : List Nat) (octets : ∀ b ∈ bytes, b < 256) (width : Nat) :
    Limbs (decodeWords bytes width) := by
  intro w hw
  rw [decodeWords_eq, List.mem_map] at hw
  obtain ⟨i, _, rfl⟩ := hw
  exact limbAt_lt bytes octets i

theorem decodeWords_lowSum (bytes : List Nat) (octets : ∀ b ∈ bytes, b < 256) :
    ∀ width, val (decodeWords bytes width) = lowSum bytes (4 * width)
  | 0 => rfl
  | w + 1 => by
    rw [decodeWords_succ, val_append_single, decodeWords_length, decodeWords_lowSum bytes octets w,
      limbAt_value bytes octets]
    simp only [show 4 * (w + 1) = 4 * w + 3 + 1 by omega, lowSum]
    rw [show radix = 256 ^ 4 by decide, ← Nat.pow_mul, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ,
      show 4 * w + 1 + 1 = 4 * w + 2 by omega]
    rw [show 256 ^ (4 * w + 3) = 256 ^ (4 * w) * 16777216 by rw [Nat.pow_add]]
    grind

/-- Little-endian value of a list. -/
theorem lowSum_bval : ∀ (L : List Nat) (n : Nat), L.length ≤ n → lowSum L.reverse n = bval L := by
  intro L n hn
  induction n generalizing L with
  | zero =>
    have : L = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; rfl
  | succ n ih =>
    rcases Nat.lt_or_ge L.length (n + 1) with lt | ge
    · simp only [lowSum]
      rw [ih L (by omega), fromEnd_out _ _ (by simp; omega)]; simp
    · -- L.length = n + 1: split off the last element
      have hl : L.length = n + 1 := by omega
      obtain ⟨init, last, rfl⟩ : ∃ init last, L = init ++ [last] := by
        rcases List.eq_nil_or_concat L with h | ⟨I, b, h⟩
        · rw [h] at hl; simp at hl
        · exact ⟨I, b, by rw [h, List.concat_eq_append]⟩
      have il : init.length = n := by simp at hl; omega
      simp only [lowSum]
      have same : ∀ k, k < n → fromEnd (init ++ [last]).reverse k = fromEnd init.reverse k := by
        intro k hk
        unfold fromEnd
        rw [List.reverse_reverse, List.reverse_reverse, List.getD_eq_getElem?_getD,
          List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
      have low : lowSum (init ++ [last]).reverse n = lowSum init.reverse n := by
        have : ∀ m, m ≤ n → lowSum (init ++ [last]).reverse m = lowSum init.reverse m := by
          intro m hm
          induction m with
          | zero => rfl
          | succ m ihm => simp only [lowSum]; rw [ihm (by omega), same m (by omega)]
        exact this n (Nat.le_refl n)
      rw [low, ih init (by omega), bval_append]
      unfold fromEnd
      rw [List.reverse_reverse, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), il]
      simp [bval]

theorem bytesValue_eq_beval (bytes : List Nat) : bytesValue bytes = beval bytes := by
  have : ∀ (bs : List Nat) (v : Nat), bs.foldl (fun v b => 256 * v + b) v =
      bval bs.reverse + 256 ^ bs.length * v := by
    intro bs
    induction bs with
    | nil => intro v; simp [bval]
    | cons b bs ih =>
      intro v
      rw [List.foldl_cons, ih, List.reverse_cons, bval_append]
      simp only [bval, List.length_reverse, List.length_cons, Nat.pow_succ]
      grind
  rw [bytesValue, this, beval]; simp

/-- `decode_words` gives the value of at most `4 width` octets. -/
theorem decodeWords_value (bytes : List Nat) (octets : ∀ b ∈ bytes, b < 256) (width : Nat)
    (fits : bytes.length ≤ 4 * width) :
    val (decodeWords bytes width) = bytesValue bytes ∧ (decodeWords bytes width).length = width ∧
      Limbs (decodeWords bytes width) := by
  refine ⟨?_, decodeWords_length bytes width, decodeWords_limbs bytes octets width⟩
  rw [decodeWords_lowSum bytes octets, bytesValue_eq_beval, beval]
  have := lowSum_bval bytes.reverse (4 * width) (by simp; omega)
  rwa [List.reverse_reverse] at this

theorem bytesValue_lt (bytes : List Nat) (octets : ∀ b ∈ bytes, b < 256) :
    bytesValue bytes < 256 ^ bytes.length := by
  rw [bytesValue_eq_beval, beval]
  have := bval_lt bytes.reverse (fun o h => octets o (List.mem_reverse.mp h))
  simpa using this

theorem bytesValue_append (as bs : List Nat) :
    bytesValue (as ++ bs) = bytesValue as * 256 ^ bs.length + bytesValue bs := by
  rw [bytesValue_eq_beval, bytesValue_eq_beval, bytesValue_eq_beval, beval, beval, beval,
    List.reverse_append, bval_append, List.length_reverse]
  grind

/-- A first octet that is not zero puts the value at or above `256^(n - 1)`. -/
theorem bytesValue_ge (b : Nat) (rest : List Nat) (hb : b ≠ 0) :
    256 ^ rest.length ≤ bytesValue (b :: rest) := by
  have := bytesValue_append [b] rest
  simp only [List.singleton_append] at this
  rw [this]
  have : bytesValue [b] = b := by simp [bytesValue]
  rw [this]
  have : 256 ^ rest.length ≤ b * 256 ^ rest.length := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hb)
  omega

end NetCrypto.MontgomeryBytes
