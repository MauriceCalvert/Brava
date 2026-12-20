import Lean

/-!
`Hash.to_hex` of `standard_source/Hash/hash.brava` (constant-time
follow-up of `docs/implement/net_qualification/b1_constant_time.md`).

`hex_digit` computes the code point of the lowercase hexadecimal digit of
the low nibble arithmetically: `'0' + n + 39 * ((n + 6) >> 4)`.

* `hexDigit_eq`: for every `n` it is the digit of `n mod 16` in
  `"0123456789abcdef"`, the table the former `case` held;
* `hexDigit_ranges`: the conversions to `HexNibble` (0..15), `HexLetter`
  (0..1) and `HexCode` (0x30..0x66) never fail, and the code is a Unicode
  scalar value below the surrogates, so `CodePoint'code` always answers and
  the `"0"` fallback is never reached;
* `toHex_eq`: `to_hex` of the digest octets is the lowercase hexadecimal
  encoding, high nibble first.
-/
namespace NetCrypto.HashHex

/-- The digits, as code points. -/
def digits : List Nat := "0123456789abcdef".toList.map Char.toNat

/-- `hex_digit(n)`: the code point it returns. -/
def hexDigit (n : Nat) : Nat :=
  let nibble := n &&& 15
  let letter := (nibble + 6) >>> 4
  48 + nibble + 39 * letter

/-- The specification: the digit of `n mod 16`. -/
def hexDigitSpec (n : Nat) : Nat := digits.getD (n % 16) 0

theorem nibble_eq (n : Nat) : n &&& 15 = n % 16 := Nat.and_two_pow_sub_one_eq_mod n 4

theorem hexDigit_eq (n : Nat) : hexDigit n = hexDigitSpec n := by
  have h : ∀ k, k < 16 → 48 + k + 39 * ((k + 6) >>> 4) = digits.getD k 0 := by decide
  unfold hexDigit hexDigitSpec
  simp only [nibble_eq]
  exact h _ (Nat.mod_lt _ (by decide))

/-- Every conversion of `hex_digit` is in range for every input. -/
theorem hexDigit_ranges (n : Nat) :
    n &&& 15 ≤ 15 ∧ ((n &&& 15) + 6) >>> 4 ≤ 1 ∧ 0x30 ≤ hexDigit n ∧ hexDigit n ≤ 0x30 + 15 + 39 ∧
      hexDigit n < 0xD800 := by
  have h : ∀ k, k < 16 → k ≤ 15 ∧ (k + 6) >>> 4 ≤ 1 ∧ 0x30 ≤ 48 + k + 39 * ((k + 6) >>> 4) ∧
      48 + k + 39 * ((k + 6) >>> 4) ≤ 0x30 + 15 + 39 ∧ 48 + k + 39 * ((k + 6) >>> 4) < 0xD800 := by decide
  unfold hexDigit
  simp only [nibble_eq]
  exact h _ (Nat.mod_lt _ (by decide))

/-- `to_hex`: the two digits of each octet, high nibble first. -/
def toHex (bytes : List Nat) : List Nat :=
  bytes.foldl (fun text b => text ++ [hexDigit (b >>> 4)] ++ [hexDigit (b &&& 15)]) []

/-- Lowercase hexadecimal of octets. -/
def hexSpec (bytes : List Nat) : List Nat :=
  bytes.flatMap fun b => [digits.getD (b / 16) 0, digits.getD (b % 16) 0]

theorem toHex_eq (bytes : List Nat) (octets : ∀ b ∈ bytes, b < 256) : toHex bytes = hexSpec bytes := by
  have go : ∀ (bs acc : List Nat), (∀ b ∈ bs, b < 256) →
      bs.foldl (fun text b => text ++ [hexDigit (b >>> 4)] ++ [hexDigit (b &&& 15)]) acc = acc ++ hexSpec bs := by
    intro bs
    induction bs with
    | nil => intro acc _; simp [hexSpec]
    | cons b bs ih =>
      intro acc h
      rw [List.foldl_cons, ih _ (fun x hx => h x (by simp [hx]))]
      have hb := h b (by simp)
      have hi : hexDigit (b >>> 4) = digits.getD (b / 16) 0 := by
        rw [hexDigit_eq, hexDigitSpec, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]
      have lo : hexDigit (b &&& 15) = digits.getD (b % 16) 0 := by
        rw [hexDigit_eq, hexDigitSpec, nibble_eq, Nat.mod_mod]
      simp [hexSpec, hi, lo]
  have := go bytes [] octets
  rw [List.nil_append] at this
  exact this

/-- The SHA-256 digest of `abc` (FIPS 180-4), shown by `to_hex`. -/
theorem toHex_abc : toHex [0xba, 0x78, 0x16, 0xbf, 0x8f, 0x01, 0xcf, 0xea, 0x41, 0x41, 0x40, 0xde, 0x5d, 0xae,
    0x22, 0x23, 0xb0, 0x03, 0x61, 0xa3, 0x96, 0x17, 0x7a, 0x9c, 0xb4, 0x10, 0xff, 0x61, 0xf2, 0x00, 0x15, 0xad] =
    "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad".toList.map Char.toNat := by
  decide +kernel

end NetCrypto.HashHex
