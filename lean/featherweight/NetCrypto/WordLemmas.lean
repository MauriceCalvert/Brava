/-!
Word-level lemmas shared by the SHA-256, ChaCha20 and Poly1305 proofs:
masks, shifts and disjoint ORs on natural numbers, stated as
arithmetic (`/`, `%`, `+`, `*`) so that `omega` can finish.
-/
namespace NetCrypto.WordLemmas

theorem mask_eq_mod (x n : Nat) : x &&& (2 ^ n - 1) = x % 2 ^ n := Nat.and_two_pow_sub_one_eq_mod x n

theorem shr_eq_div (x n : Nat) : x >>> n = x / 2 ^ n := Nat.shiftRight_eq_div_pow x n

theorem shl_eq_mul (x n : Nat) : x <<< n = x * 2 ^ n := Nat.shiftLeft_eq x n

/-- A disjoint OR is a sum: the low operand fits below bit `k`. -/
theorem or_mul_eq_add {a k : Nat} (b : Nat) (h : a < 2 ^ k) : a ||| b * 2 ^ k = a + b * 2 ^ k := by
  rw [Nat.or_comm, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt h]; omega

theorem mul_or_eq_add {a k : Nat} (b : Nat) (h : a < 2 ^ k) : b * 2 ^ k ||| a = b * 2 ^ k + a := by
  rw [Nat.or_comm, or_mul_eq_add b h]; omega

/-- The complement of a word below `2^n` within `n` bits. -/
theorem xor_ones {x n : Nat} (h : x < 2 ^ n) : x ^^^ (2 ^ n - 1) = 2 ^ n - 1 - x := by
  apply Nat.eq_of_testBit_eq
  intro i
  have e : 2 ^ n - 1 - x = 2 ^ n - (x + 1) := by omega
  rw [e, Nat.testBit_two_pow_sub_succ h, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < n
  · simp [hi]
  · have : x < 2 ^ i := Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega))
    simp [hi, Nat.testBit_lt_two_pow this]

/-- `2^w - 1` shifted right by `w - n` is `2^n - 1`. -/
theorem ones_shr {w n : Nat} (h : n ≤ w) : (2 ^ w - 1) >>> (w - n) = 2 ^ n - 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
  simp only [decide_eq_decide]; omega

/-- The low `n` bits of `x`, moved to the top of a `w`-bit word, are `x`
shifted left by `w - n` and cut to `w` bits. -/
theorem low_bits_shl {x w n : Nat} (h : n ≤ w) :
    (x % 2 ^ n) <<< (w - n) = (x <<< (w - n)) % 2 ^ w := by
  rw [shl_eq_mul, shl_eq_mul]
  have e : 2 ^ w = 2 ^ n * 2 ^ (w - n) := by rw [← Nat.pow_add]; congr 1; omega
  rw [e, Nat.mul_mod_mul_right]

theorem shr_lt {x w n : Nat} (hx : x < 2 ^ w) (h : n ≤ w) : x >>> (w - n) < 2 ^ n := by
  rw [shr_eq_div, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
  have : n + (w - n) = w := by omega
  rw [this]; exact hx

theorem mod_lt_pow (x n : Nat) : x % 2 ^ n < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos _)

/-- The AND of two words split at bit `k` splits likewise. -/
theorem and_split {a m k : Nat} (b n : Nat) (ha : a < 2 ^ k) (hm : m < 2 ^ k) :
    (a + b * 2 ^ k) &&& (m + n * 2 ^ k) = (a &&& m) + (b &&& n) * 2 ^ k := by
  have hl : (a &&& m) < 2 ^ k := Nat.and_lt_two_pow _ hm
  rw [← or_mul_eq_add b ha, ← or_mul_eq_add n hm, ← or_mul_eq_add _ hl]
  rw [← shl_eq_mul, ← shl_eq_mul, ← shl_eq_mul]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hi : k ≤ i
  · have h1 : a.testBit i = false := Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hi))
    have h2 : m.testBit i = false := Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) hi))
    simp [h1, h2, hi]
  · simp [hi]

theorem xor_eq_zero_iff {a b : Nat} : a ^^^ b = 0 ↔ a = b := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    have := congrArg (fun x => Nat.testBit x i) h
    simp only [Nat.testBit_xor, Nat.testBit_zero] at this
    revert this; cases a.testBit i <;> cases b.testBit i <;> simp
  · rintro rfl; exact Nat.xor_self a

end NetCrypto.WordLemmas
