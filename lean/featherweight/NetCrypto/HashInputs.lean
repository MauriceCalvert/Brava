import Std

/-! The software Hash implementation addresses up to four input lists
without making a concatenation copy. The SHA schedule uses positive,
one-based offsets. The SHA-512 addition computes its carry in halves. -/

namespace NetCrypto.HashInputs

private def octet (xs : List Nat) (pos : Nat) : Nat :=
  xs[pos - 1]?.getD 0

private theorem at_append (a b : List Nat) (pos : Nat) (positive : pos > 0) :
    octet (a ++ b) pos = if pos ≤ a.length then octet a pos else octet b (pos - a.length) := by
  unfold octet
  by_cases left : pos ≤ a.length
  · rw [ite_eq_left left, List.getElem?_append_left (by omega)]
  · rw [ite_eq_right left, List.getElem?_append_right (by omega)]
    congr 2
    omega

theorem segments_eq_concat (a b c d : List Nat) (pos : Nat) (positive : pos > 0) :
    (if pos ≤ a.length then octet a pos
     else if pos ≤ a.length + b.length then octet b (pos - a.length)
     else if pos ≤ a.length + b.length + c.length then octet c (pos - (a.length + b.length))
     else octet d (pos - (a.length + b.length + c.length))) = octet (a ++ b ++ c ++ d) pos := by
  simp only [List.append_assoc]
  rw [at_append a (b ++ (c ++ d)) pos positive]
  split
  · rfl
  · rename_i left
    rw [at_append b (c ++ d) (pos - a.length) (by omega)]
    by_cases second : pos ≤ a.length + b.length
    · rw [ite_eq_left second, ite_eq_left (by omega : pos - a.length ≤ b.length)]
    · rw [ite_eq_right second, ite_eq_right (by omega : ¬ pos - a.length ≤ b.length)]
      rw [at_append c d (pos - a.length - b.length) (by omega)]
      by_cases third : pos ≤ a.length + b.length + c.length
      · rw [ite_eq_left third, ite_eq_left (by omega : pos - a.length - b.length ≤ c.length)]
        congr 1
        omega
      · rw [ite_eq_right third, ite_eq_right (by omega : ¬ pos - a.length - b.length ≤ c.length)]
        congr 1
        omega

theorem add_halves (a b : Nat) (_ha : a < 2^64) (_hb : b < 2^64) :
    let low := (a &&& 0xFFFF_FFFF) + (b &&& 0xFFFF_FFFF)
    let carry := low >>> 32 &&& 1
    let high := ((a >>> 32) &&& 0xFFFF_FFFF) + ((b >>> 32) &&& 0xFFFF_FFFF) + carry
    (((high &&& 0xFFFF_FFFF) <<< 32) ||| (low &&& 0xFFFF_FFFF)) = (a + b) % 2^64 := by
  dsimp
  have and32 (n : Nat) : n &&& 0xFFFF_FFFF = n % 4294967296 :=
    Nat.and_two_pow_sub_one_eq_mod n 32
  have and1 (n : Nat) : n &&& 1 = n % 2 :=
    Nat.and_two_pow_sub_one_eq_mod n 1
  simp only [and32, and1, Nat.shiftRight_eq_div_pow]
  have lowbound : (a % 4294967296 + b % 4294967296) % 4294967296 < 2^32 :=
    Nat.mod_lt _ (by decide)
  rw [← Nat.shiftLeft_add_eq_or_of_lt lowbound, Nat.shiftLeft_eq]
  change ((((a / 4294967296) % 4294967296 + (b / 4294967296) % 4294967296 +
      ((a % 4294967296 + b % 4294967296) / 4294967296) % 2) % 4294967296) *
      4294967296 + (a % 4294967296 + b % 4294967296) % 4294967296) =
    (a + b) % 18446744073709551616
  omega

theorem masked_add (a b : Nat) :
    ((a &&& 0xFFFF_FFFF) + (b &&& 0xFFFF_FFFF)) &&& 0xFFFF_FFFF =
    (a + b) &&& 0xFFFF_FFFF := by
  have mask (n : Nat) : n &&& 0xFFFF_FFFF = n % 2^32 :=
    Nat.and_two_pow_sub_one_eq_mod n 32
  simp only [mask]
  exact (Nat.add_mod a b (2^32)).symm

theorem mask_word (word : Nat) (bounded : word < 2^32) :
    word &&& 0xFFFF_FFFF = word :=
  (Nat.and_two_pow_sub_one_eq_mod word 32).trans (Nat.mod_eq_of_lt bounded)

end NetCrypto.HashInputs
