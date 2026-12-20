import NetCrypto.AeadSpec
import NetCrypto.ChachaImpl
import NetCrypto.Poly1305Impl
import NetCrypto.HmacImpl

/-!
# `NetChachaAead`: the Brava ChaCha20-Poly1305 equals RFC 8439 §2.8

Implementation model of `seal_record`, `open_record`, `record_tag`,
`padding` and `length_le` (pinned to the source by
`tools/check_tls_crypto.py`), proven equal to `AeadSpec`.

`MAX_LENGTH = 2 ** 32` is the Core bound on every collection's length
(R-07-COLL-6): the theorems assume it for the lists they are given.

Main theorems: `sealRecord_eq`, `openRecord_eq`, `openRecord_wrong_tag`,
`openRecord_seal`.
-/
namespace NetCrypto.AeadImpl
open NetCrypto.ChachaSpec NetCrypto.AeadSpec NetCrypto.WordLemmas

/-- `MAX_LENGTH`. -/
def maxLength : Nat := 2 ^ 32

/-- `padding`. -/
def padding (length : Nat) : Nat :=
  let last := length % 16
  if last = 0 then 0 else 16 - last

/-- `length_le`. -/
def lengthLe (size : Nat) : List Nat :=
  ((List.range' 1 8).foldl (fun (bp : List Nat × Nat) _ => (bp.1 ++ [bp.2 &&& 255], bp.2 >>> 8)) ([], size)).1

/-- `record_tag`: `repeat(List(0), n)` is `n` zero octets, `left(block, 32)`
the first 32. -/
def recordTag (key nonce ciphertext associated : List Nat) : Option (List Nat) :=
  match ChachaImpl.keystreamBlock key nonce 0 with
  | none => none
  | some blk =>
    let aadPad := padding associated.length
    let dataPad := padding ciphertext.length
    if associated.length + aadPad + ciphertext.length + dataPad + 2 * 8 > maxLength then none
    else Poly1305Impl.authenticate (blk.take 32)
      (associated ++ List.replicate aadPad 0 ++ ciphertext ++ List.replicate dataPad 0 ++
        lengthLe associated.length ++ lengthLe ciphertext.length)

/-- `seal_record` (`PAYLOAD_COUNTER = 1`, `POLY_TAG_BYTES = 16`). -/
def sealRecord (key nonce plaintext associated : List Nat) : Option (List Nat) :=
  match ChachaImpl.xorStream key nonce 1 plaintext with
  | none => none
  | some ciphertext =>
    if ciphertext.length > maxLength - 16 then none
    else
      match recordTag key nonce ciphertext associated with
      | some t => some (ciphertext ++ t)
      | none => none

/-- `open_record`: `left(sealed, n - 16)` and `right(sealed, 16)`. -/
def openRecord (key nonce sealed associated : List Nat) : Option (List Nat) :=
  if sealed.length < 16 then none
  else
    let ciphertext := sealed.take (sealed.length - 16)
    let supplied := sealed.drop (sealed.length - 16)
    match recordTag key nonce ciphertext associated with
    | none => none
    | some expected =>
      if !HmacImpl.constantTimeEqual expected supplied then none
      else ChachaImpl.xorStream key nonce 1 ciphertext

/-! ### Pieces -/

def Octets (xs : List Nat) : Prop := ∀ b ∈ xs, b < 256

theorem lengthLe_eq (n : Nat) : lengthLe n = le64 n := by
  have m : ∀ x, x &&& 255 = x % 256 := fun x => mask_eq_mod x 8
  simp only [lengthLe, le64, List.range', List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, m,
    shr_eq_div, Nat.div_div_eq_div_mul, List.range, List.range.loop, List.map, Nat.reduceMul, Nat.reducePow,
    Nat.pow_zero, Nat.div_one, Nat.pow_one]

theorem padding_eq (n : Nat) : padding n = (16 - n % 16) % 16 := by
  unfold padding
  dsimp only
  split <;> omega

theorem input_eq (aad ct : List Nat) :
    aad ++ List.replicate (padding aad.length) 0 ++ ct ++ List.replicate (padding ct.length) 0 ++
      lengthLe aad.length ++ lengthLe ct.length = macData aad ct := by
  rw [macData, pad16, pad16, padding_eq, padding_eq, lengthLe_eq, lengthLe_eq]

theorem block_octets (key nonce : List Nat) (counter : Nat) : Octets (block key counter nonce) := by
  intro b hb
  simp only [block, List.mem_flatMap] at hb
  obtain ⟨w, _, hw⟩ := hb
  exact ChachaImpl.octets32_octets w b hw

theorem xor_octet {a b : Nat} (ha : a < 256) (hb : b < 256) : a ^^^ b < 256 :=
  Nat.xor_lt_two_pow (n := 8) ha hb

theorem zipWith_octets {xs ys : List Nat} (hx : Octets xs) (hy : Octets ys) :
    Octets (List.zipWith (· ^^^ ·) xs ys) := by
  intro b hb
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
  rw [List.getElem_zipWith]
  exact xor_octet (hx _ (List.getElem_mem _)) (hy _ (List.getElem_mem _))

theorem encrypt_octets (key nonce : List Nat) (counter : Nat) (m : List Nat) (hm : Octets m) :
    Octets (encrypt key counter nonce m) := by
  intro b hb
  simp only [encrypt, List.mem_flatten, List.mem_map] at hb
  obtain ⟨l, ⟨j, _, rfl⟩, hb⟩ := hb
  exact zipWith_octets (fun x hx => hm x (List.mem_of_mem_drop (List.mem_of_mem_take hx))) (block_octets _ _ _) b hb

theorem encrypt_length : ∀ (n : Nat) (key nonce : List Nat) (counter : Nat) (m : List Nat), m.length ≤ n →
    (encrypt key counter nonce m).length = m.length
  | n, key, nonce, counter, m, hn => by
    by_cases h : m.length = 0
    · rw [List.length_eq_zero_iff.mp h, ChachaImpl.encrypt_nil]
    · rw [ChachaImpl.encrypt_cons _ _ _ _ (by omega), List.length_append, List.length_zipWith, ChachaImpl.block_length,
        encrypt_length (n - 64) key nonce (counter + 1) (m.drop 64) (by simp; omega)]
      simp only [List.length_take, List.length_drop]
      omega
  termination_by n => n
  decreasing_by omega

/-- Encrypting twice from the same counter restores the message. -/
theorem encrypt_encrypt : ∀ (n : Nat) (key nonce : List Nat) (counter : Nat) (m : List Nat), m.length ≤ n →
    encrypt key counter nonce (encrypt key counter nonce m) = m
  | n, key, nonce, counter, m, hn => by
    by_cases h : m.length = 0
    · rw [List.length_eq_zero_iff.mp h, ChachaImpl.encrypt_nil, ChachaImpl.encrypt_nil]
    · have bl := ChachaImpl.block_length key nonce counter
      rw [ChachaImpl.encrypt_cons key nonce counter m (by omega)]
      generalize hz : List.zipWith (· ^^^ ·) (m.take 64) (block key counter nonce) = z
      have zl : z.length = min m.length 64 := by rw [← hz, List.length_zipWith, bl]; simp; omega
      have rl := encrypt_length (n - 64) key nonce (counter + 1) (m.drop 64) (by simp; omega)
      have tk : (z ++ encrypt key (counter + 1) nonce (m.drop 64)).take 64 = z := by
        rw [List.take_append, List.take_of_length_le (by omega : z.length ≤ 64)]
        by_cases e : m.length ≤ 64
        · have : m.drop 64 = [] := List.drop_eq_nil_of_le (by omega)
          rw [this, ChachaImpl.encrypt_nil, List.take_nil, List.append_nil]
        · rw [show 64 - z.length = 0 by omega, List.take_zero, List.append_nil]
      have dr : (z ++ encrypt key (counter + 1) nonce (m.drop 64)).drop 64 =
          encrypt key (counter + 1) nonce (m.drop 64) := by
        rw [List.drop_append, List.drop_eq_nil_of_le (by omega : z.length ≤ 64), List.nil_append]
        by_cases e : m.length ≤ 64
        · have : m.drop 64 = [] := List.drop_eq_nil_of_le (by omega)
          rw [this, ChachaImpl.encrypt_nil, List.drop_nil]
        · rw [show 64 - z.length = 0 by omega, List.drop_zero]
      rw [ChachaImpl.encrypt_cons _ _ _ _ (by simp; omega), tk, dr,
        encrypt_encrypt (n - 64) key nonce (counter + 1) (m.drop 64) (by simp; omega), ← hz]
      have back : List.zipWith (· ^^^ ·) (List.zipWith (· ^^^ ·) (m.take 64) (block key counter nonce))
          (block key counter nonce) = m.take 64 := by
        apply List.ext_getElem
        · simp only [List.length_zipWith, List.length_take, bl]; omega
        · intro i h1 h2
          simp only [List.getElem_zipWith]
          rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      rw [back, List.take_append_drop]
  termination_by n => n
  decreasing_by omega

theorem macData_octets {aad ct : List Nat} (ha : Octets aad) (hc : Octets ct) : Octets (macData aad ct) := by
  have z : ∀ n, Octets (List.replicate n 0) := fun n b hb => by rw [List.eq_of_mem_replicate hb]; decide
  have l : ∀ n, Octets (le64 n) := fun n b hb => by
    simp only [le64, List.mem_map] at hb
    obtain ⟨i, _, rfl⟩ := hb
    exact Nat.mod_lt _ (by decide)
  intro b hb
  simp only [macData, pad16, List.mem_append] at hb
  rcases hb with ((((hb | hb) | hb) | hb) | hb) | hb
  · exact ha b hb
  · exact z _ b hb
  · exact hc b hb
  · exact z _ b hb
  · exact l _ b hb
  · exact l _ b hb

theorem mac_length (msg key : List Nat) : (Poly1305Spec.mac msg key).length = 16 := by
  simp [Poly1305Spec.mac, Poly1305Spec.leBytes16]

/-- The bound `record_tag` checks before it authenticates. -/
abbrev Fits (aad ct : List Nat) : Prop :=
  aad.length + padding aad.length + ct.length + padding ct.length + 2 * 8 ≤ maxLength

theorem recordTag_eq (key nonce ct aad : List Nat) (hk : Octets key) (hn : Octets nonce) (lk : key.length = 32)
    (ln : nonce.length = 12) (hc : Octets ct) (ha : Octets aad) :
    recordTag key nonce ct aad = if Fits aad ct then some (tag key nonce ct aad) else none := by
  unfold recordTag
  rw [ChachaImpl.keystreamBlock_eq key nonce hk hn lk ln 0 (by decide)]
  dsimp only
  by_cases f : Fits aad ct
  · rw [if_neg (by omega), if_pos f, input_eq]
    have bo : Poly1305Impl.Octets ((block key 0 nonce).take 32) :=
      fun b hb => block_octets key nonce 0 b (List.mem_of_mem_take hb)
    rw [Poly1305Impl.authenticate_eq _ _ bo (macData_octets ha hc)
      (by rw [List.length_take, ChachaImpl.block_length]; rfl)]
    rfl
  · rw [if_pos (by omega), if_neg f]

/-- **`seal_record` is RFC 8439 §2.8 encryption** (ciphertext, then tag)
whenever the authenticated data fit `MAX_LENGTH`; otherwise `NONE`. -/
theorem sealRecord_eq (key nonce plaintext aad : List Nat) (hk : Octets key) (hn : Octets nonce)
    (lk : key.length = 32) (ln : nonce.length = 12) (hp : Octets plaintext) (ha : Octets aad)
    (bp : plaintext.length ≤ maxLength) :
    sealRecord key nonce plaintext aad = if Fits aad plaintext then some (aeadSeal key nonce plaintext aad) else none := by
  unfold sealRecord
  rw [ChachaImpl.xorStream_eq key nonce hk hn lk ln 1 (by decide) plaintext,
    if_pos (by unfold maxLength at bp; omega)]
  dsimp only
  have el := encrypt_length plaintext.length key nonce 1 plaintext (Nat.le_refl _)
  rw [recordTag_eq key nonce _ aad hk hn lk ln (encrypt_octets key nonce 1 plaintext hp) ha]
  unfold Fits at *
  rw [el]
  by_cases f : aad.length + padding aad.length + plaintext.length + padding plaintext.length + 2 * 8 ≤ maxLength
  · rw [if_neg (by unfold maxLength at f ⊢; omega), if_pos f, if_pos f]
    rfl
  · rw [if_neg f, if_neg f]
    split <;> rfl

/-- **`open_record` is RFC 8439 §2.8 decryption**: with the tag checked
against the computed one, and `NONE` where the data exceed `MAX_LENGTH`. -/
theorem openRecord_eq (key nonce sealed aad : List Nat) (hk : Octets key) (hn : Octets nonce)
    (lk : key.length = 32) (ln : nonce.length = 12) (hs : Octets sealed) (ha : Octets aad)
    (bs : sealed.length ≤ maxLength) :
    openRecord key nonce sealed aad =
      if Fits aad (sealed.take (sealed.length - 16)) then aeadOpen key nonce sealed aad else none := by
  unfold openRecord aeadOpen
  by_cases s16 : sealed.length < 16
  · simp only [if_pos s16, ite_self]
  · rw [if_neg s16, if_neg s16]
    dsimp only
    have hc : Octets (sealed.take (sealed.length - 16)) := fun b hb => hs b (List.mem_of_mem_take hb)
    rw [recordTag_eq key nonce _ aad hk hn lk ln hc ha]
    by_cases f : Fits aad (sealed.take (sealed.length - 16))
    · rw [if_pos f, if_pos f]
      dsimp only
      by_cases t : tag key nonce (sealed.take (sealed.length - 16)) aad = sealed.drop (sealed.length - 16)
      · have ct : HmacImpl.constantTimeEqual (tag key nonce (sealed.take (sealed.length - 16)) aad)
            (sealed.drop (sealed.length - 16)) = true := (HmacImpl.constantTimeEqual_iff _ _).mpr t
        rw [ct, if_pos t, ChachaImpl.xorStream_eq key nonce hk hn lk ln 1 (by decide)]
        simp only [Bool.not_true, Bool.false_eq_true, if_false]
        rw [if_pos (by unfold counterFits; simp only [List.length_take]; unfold maxLength at bs; omega)]
      · have ct : HmacImpl.constantTimeEqual (tag key nonce (sealed.take (sealed.length - 16)) aad)
            (sealed.drop (sealed.length - 16)) = false := by
          cases e : HmacImpl.constantTimeEqual _ _
          · rfl
          · exact absurd ((HmacImpl.constantTimeEqual_iff _ _).mp e) t
        rw [ct, if_neg t]
        rfl
    · rw [if_neg f, if_neg f]

/-- **`open_record` releases no plaintext under a wrong tag**: any result
it returns came through a tag equal to the RFC tag of the ciphertext,
and is the RFC decryption of that ciphertext. -/
theorem openRecord_some (key nonce sealed aad out : List Nat) (hk : Octets key) (hn : Octets nonce)
    (lk : key.length = 32) (ln : nonce.length = 12) (hs : Octets sealed) (ha : Octets aad)
    (bs : sealed.length ≤ maxLength) (h : openRecord key nonce sealed aad = some out) :
    16 ≤ sealed.length ∧
      tag key nonce (sealed.take (sealed.length - 16)) aad = sealed.drop (sealed.length - 16) ∧
      out = encrypt key 1 nonce (sealed.take (sealed.length - 16)) := by
  rw [openRecord_eq key nonce sealed aad hk hn lk ln hs ha bs] at h
  split at h
  · unfold aeadOpen at h
    split at h
    · cases h
    · dsimp only at h
      split at h
      · cases h; exact ⟨by omega, by assumption, rfl⟩
      · cases h
  · cases h

theorem openRecord_wrong_tag (key nonce sealed aad : List Nat) (hk : Octets key) (hn : Octets nonce)
    (lk : key.length = 32) (ln : nonce.length = 12) (hs : Octets sealed) (ha : Octets aad)
    (bs : sealed.length ≤ maxLength)
    (wrong : tag key nonce (sealed.take (sealed.length - 16)) aad ≠ sealed.drop (sealed.length - 16)) :
    openRecord key nonce sealed aad = none := by
  cases e : openRecord key nonce sealed aad with
  | none => rfl
  | some out => exact absurd (openRecord_some key nonce sealed aad out hk hn lk ln hs ha bs e).2.1 wrong

/-- RFC 8439 §2.8 decryption inverts encryption. -/
theorem aeadOpen_seal (key nonce plaintext aad : List Nat) :
    aeadOpen key nonce (aeadSeal key nonce plaintext aad) aad = some plaintext := by
  have el := encrypt_length plaintext.length key nonce 1 plaintext (Nat.le_refl _)
  have tl := mac_length (macData aad (encrypt key 1 nonce plaintext)) (otk key nonce)
  unfold aeadOpen aeadSeal tag
  dsimp only
  rw [List.length_append, tl, if_neg (by omega), Nat.add_sub_cancel, List.take_left' rfl, List.drop_left' rfl,
    if_pos rfl, encrypt_encrypt plaintext.length key nonce 1 plaintext (Nat.le_refl _)]

/-- **Round trip**: `open_record` of what `seal_record` produced returns
the plaintext. -/
theorem openRecord_sealRecord (key nonce plaintext aad sealed : List Nat) (hk : Octets key) (hn : Octets nonce)
    (lk : key.length = 32) (ln : nonce.length = 12) (hp : Octets plaintext) (ha : Octets aad)
    (bp : plaintext.length ≤ maxLength - 16) (h : sealRecord key nonce plaintext aad = some sealed) :
    openRecord key nonce sealed aad = some plaintext := by
  rw [sealRecord_eq key nonce plaintext aad hk hn lk ln hp ha (by omega)] at h
  split at h
  · rename_i f
    cases h
    have el := encrypt_length plaintext.length key nonce 1 plaintext (Nat.le_refl _)
    have tl := mac_length (macData aad (encrypt key 1 nonce plaintext)) (otk key nonce)
    have len : (aeadSeal key nonce plaintext aad).length = plaintext.length + 16 := by
      unfold aeadSeal tag; dsimp only; rw [List.length_append, tl, el]
    have hs : Octets (aeadSeal key nonce plaintext aad) := by
      intro b hb
      unfold aeadSeal tag at hb
      rcases List.mem_append.mp hb with hb | hb
      · exact encrypt_octets key nonce 1 plaintext hp b hb
      · simp only [Poly1305Spec.mac, Poly1305Spec.leBytes16, List.mem_map] at hb
        obtain ⟨i, _, rfl⟩ := hb
        exact Nat.mod_lt _ (by decide)
    rw [openRecord_eq key nonce _ aad hk hn lk ln hs ha (by unfold maxLength at bp ⊢; omega),
      aeadOpen_seal]
    have tk : (aeadSeal key nonce plaintext aad).take ((aeadSeal key nonce plaintext aad).length - 16) =
        encrypt key 1 nonce plaintext := by
      rw [len, Nat.add_sub_cancel]
      unfold aeadSeal; dsimp only
      exact List.take_left' el
    rw [tk]
    unfold Fits at f ⊢
    rw [el, if_pos f]
  · cases h

end NetCrypto.AeadImpl