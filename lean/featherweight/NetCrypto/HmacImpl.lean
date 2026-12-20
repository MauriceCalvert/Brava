import NetCrypto.HmacSpec
import NetCrypto.Sha256Impl

/-!
The Brava HMAC-SHA-256 (`Hash.hmac_256`), `Hash.constant_time_equal`
and HKDF-SHA-256 (`NetTlsKeys.extract`, `NetTlsKeys.expand`) as Lean
models, and the proofs that they compute the RFC models of
`HmacSpec.lean`.

Main theorems: `hmac256_eq`, `constantTimeEqual_iff`, `extract_eq`,
`expand_eq`, `expand_length`, `expand_wrong_secret`, `extract_absent_salt`.
-/
namespace NetCrypto.HmacImpl
open NetCrypto.Sha256Spec NetCrypto.Sha256Impl NetCrypto.HmacSpec NetCrypto.WordLemmas

/-! ### The Brava functions -/

/-- `hmac_256`: the key octet of round `i` (`key_byte`), 0 past the key. -/
def keyByte (blockKey : List Nat) (i : Nat) : Nat := if i ≤ blockKey.length then at1 blockKey i else 0

/-- The loop `for i in 1..SHA_256_BLOCK` of `hmac_256`: `(inner, outer)`. -/
def pads (blockKey : List Nat) : List Nat × List Nat :=
  (List.range' 1 64).foldl
    (fun io i => (io.1 ++ [lowByte (keyByte blockKey i ^^^ 0x36)], io.2 ++ [lowByte (keyByte blockKey i ^^^ 0x5C)]))
    ([], [])

/-- `hmac_256`. -/
def hmac256 (key data : List Nat) : List Nat :=
  let blockKey := if key.length > 64 then sha256Bytes key else key
  let io := pads blockKey
  sha256Bytes (io.2 ++ sha256Bytes (io.1 ++ data))

/-- `constant_time_equal` on the two digests' octets. -/
def constantTimeEqual (a b : List Nat) : Bool :=
  if a.length ≠ b.length then false
  else (List.range' 1 a.length).foldl (fun d i => d ||| (at1 a i ^^^ at1 b i)) 0 == 0

/-- `NetTlsKeys.extract`. -/
def extract (salt inputKey : List Nat) : List Nat := hmac256 salt inputKey

/-- The `while counter <= last_block` loop of `NetTlsKeys.expand`, with
`fuel` bounding the iterations (the loop runs at most 255 times: the
counter is a `Byte`). Returns `bytes` when the loop ends, `none` where
the source returns `NONE`. -/
def expandLoop (secret info : List Nat) (last : Nat) :
    Nat → Nat → List Nat → List Nat → Option (List Nat)
  | 0, _, _, _ => none
  | fuel + 1, counter, previous, bytes =>
    if counter ≤ last then
      let block := hmac256 secret (previous ++ info ++ [counter])
      if counter = last then some (bytes ++ block)
      else if counter + 1 ≤ 255 then expandLoop secret info last fuel (counter + 1) block (bytes ++ block)
      else none
    else some bytes

/-- `NetTlsKeys.expand`: `blocks` is `Byte'try(quotient(length + 31, 32))`. -/
def expand (secret info : List Nat) (length : Nat) : Option (List Nat) :=
  if secret.length ≠ 32 then none
  else
    let blocks := (length + 32 - 1) / 32
    if blocks ≤ 255 then (expandLoop secret info blocks 256 1 [] []).map (·.take length)
    else none

/-! ### SHA-256 output: 32 octets -/

def Octets (xs : List Nat) : Prop := ∀ b ∈ xs, b < 256

theorem compress_length (H block : List Nat) (h : H.length = 8) : (compress H block).length = 8 := by
  simp [compress, Vars.toList, h]

theorem sha256_length (m : List Nat) : (sha256 m).length = 32 := by
  simp only [sha256]
  generalize blocks _ _ = bs
  have : ∀ (bs : List (List Nat)) (H : List Nat), H.length = 8 → (bs.foldl compress H).length = 8 := by
    intro bs; induction bs with
    | nil => intro H h; exact h
    | cons b bs ih => intro H h; exact ih _ (compress_length H b h)
  have h8 := this bs H0 rfl
  generalize bs.foldl compress H0 = H at h8
  rw [List.length_flatMap]
  match H, h8 with
  | [_, _, _, _, _, _, _, _], _ => rfl

theorem sha256_octets (m : List Nat) : Octets (sha256 m) := by
  intro b hb
  simp only [sha256, List.mem_flatMap, wordOctets, List.mem_map] at hb
  obtain ⟨_, _, _, _, rfl⟩ := hb
  exact Nat.mod_lt _ (by decide)

theorem octets_append {a b : List Nat} (ha : Octets a) (hb : Octets b) : Octets (a ++ b) := by
  intro x hx; rcases List.mem_append.mp hx with h | h; exact ha x h; exact hb x h

/-! ### HMAC -/

theorem foldl_pairs (f g : Nat → Nat) : ∀ (l : List Nat) (acc : List Nat × List Nat),
    l.foldl (fun io i => (io.1 ++ [f i], io.2 ++ [g i])) acc = (acc.1 ++ l.map f, acc.2 ++ l.map g)
  | [], acc => by simp
  | i :: l, acc => by rw [List.foldl_cons, foldl_pairs f g l]; simp

theorem shortKey_length (key : List Nat) : (shortKey key).length ≤ 64 := by
  unfold shortKey B
  split
  · rw [sha256_length]; decide
  · omega

theorem shortKey_octets (key : List Nat) (hk : Octets key) : Octets (shortKey key) := by
  unfold shortKey; split
  · exact sha256_octets _
  · exact hk

theorem pads_eq (key : List Nat) (hk : Octets key) :
    pads (shortKey key) = ((paddedKey key).map (· ^^^ ipad), (paddedKey key).map (· ^^^ opad)) := by
  rw [pads, foldl_pairs]
  simp only [List.nil_append, paddedKey]
  have hl := shortKey_length key
  have ho := shortKey_octets key hk
  generalize shortKey key = k at hl ho
  have e : ∀ c, c < 256 → List.map (fun i => lowByte (keyByte k i ^^^ c)) (List.range' 1 64) =
      List.map (fun x => x ^^^ c) (k ++ List.replicate (B - k.length) 0) := by
    intro c hc
    apply List.ext_getElem
    · simp [B]; omega
    intro i h1 h2
    simp only [List.length_map, List.length_range'] at h1
    rw [List.getElem_map, List.getElem_map, List.getElem_range', lowByte_eq]
    have kb : keyByte k (1 + 1 * i) = (k ++ List.replicate (B - k.length) 0)[i]'(by simp [B]; omega) := by
      unfold keyByte at1
      by_cases hi : i < k.length
      · rw [if_pos (by omega), List.getElem_append_left hi, List.getD_eq_getElem?_getD,
          (by omega : 1 + 1 * i - 1 = i), List.getElem?_eq_getElem hi]; rfl
      · rw [if_neg (by omega), List.getElem_append_right (by omega)]; simp
    rw [kb]
    apply Nat.mod_eq_of_lt
    have : (k ++ List.replicate (B - k.length) 0)[i]'(by simp [B]; omega) < 256 := by
      have m := List.getElem_mem (show i < (k ++ List.replicate (B - k.length) 0).length by simp [B]; omega)
      rcases List.mem_append.mp m with m | m
      · exact ho _ m
      · rw [(List.mem_replicate.mp m).2]; decide
    exact Nat.xor_lt_two_pow (n := 8) this hc
  rw [e 0x36 (by decide), e 0x5C (by decide)]
  rfl

theorem xor_octets (k : List Nat) (hk : Octets k) (c : Nat) (hc : c < 256) : Octets (k.map (· ^^^ c)) := by
  intro b hb
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
  exact Nat.xor_lt_two_pow (n := 8) (hk x hx) hc

theorem paddedKey_octets (key : List Nat) (hk : Octets key) : Octets (paddedKey key) := by
  apply octets_append (shortKey_octets key hk)
  intro b hb; rw [(List.mem_replicate.mp hb).2]; decide

/-- **The Brava HMAC-SHA-256 is RFC 2104 HMAC over FIPS 180-4 SHA-256**,
for every key and message of octets. -/
theorem hmac256_eq (key data : List Nat) (hk : Octets key) (hd : Octets data) :
    hmac256 key data = hmac key data := by
  have bk : (if key.length > 64 then sha256Bytes key else key) = shortKey key := by
    unfold shortKey B; split
    · exact sha256Bytes_eq key hk
    · rfl
  have pk := paddedKey_octets key hk
  simp only [hmac256, bk, pads_eq key hk, hmac]
  rw [sha256Bytes_eq _ (octets_append (xor_octets _ pk _ (by decide)) hd),
    sha256Bytes_eq _ (octets_append (xor_octets _ pk _ (by decide)) (sha256_octets _))]

theorem hmac_length (key text : List Nat) : (hmac key text).length = 32 := sha256_length _

theorem hmac_octets (key text : List Nat) : Octets (hmac key text) := sha256_octets _

/-! ### `constant_time_equal` -/

theorem foldl_or_zero : ∀ (l : List Nat) (f : Nat → Nat) (d : Nat),
    l.foldl (fun d i => d ||| f i) d = 0 ↔ d = 0 ∧ ∀ i ∈ l, f i = 0
  | [], f, d => by simp
  | i :: l, f, d => by
    rw [List.foldl_cons, foldl_or_zero l f, Nat.or_eq_zero_iff]
    simp only [List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩

/-- **`constant_time_equal` is octet-list equality** (it reads every
octet; only the lengths decide early). -/
theorem constantTimeEqual_iff (a b : List Nat) : constantTimeEqual a b = true ↔ a = b := by
  unfold constantTimeEqual
  by_cases hl : a.length = b.length
  · rw [if_neg (by omega), beq_iff_eq, foldl_or_zero]
    simp only [xor_eq_zero_iff, List.mem_range', true_and]
    constructor
    · intro h
      apply List.ext_getElem hl
      intro i h1 h2
      have := h (1 + i) ⟨0 + i, by omega, by omega⟩
      simp only [at1, List.getD_eq_getElem?_getD, Nat.add_sub_cancel_left, List.getElem?_eq_getElem h1,
        List.getElem?_eq_getElem h2, Option.getD_some] at this
      exact this
    · rintro rfl i _; rfl
  · rw [if_pos (by omega)]
    simp only [Bool.false_eq_true, false_iff]
    intro h; exact hl (h ▸ rfl)

/-! ### HKDF -/

theorem extract_eq (salt ikm : List Nat) (hs : Octets salt) (hi : Octets ikm) :
    extract salt ikm = HmacSpec.extract salt ikm := hmac256_eq salt ikm hs hi

/-- RFC 5869 §2.2: an absent salt (`HashLen` zero octets) and the empty
salt give the same PRK, since HMAC pads both to the same block. -/
theorem extract_absent_salt (ikm : List Nat) :
    HmacSpec.extract [] ikm = HmacSpec.extract (List.replicate 32 0) ikm := by
  simp only [HmacSpec.extract, hmac, paddedKey, shortKey, B]
  rfl

theorem T_octets (prk info : List Nat) : ∀ i, Octets (T prk info i)
  | 0 => by intro b hb; simp [T] at hb
  | i + 1 => hmac_octets _ _

theorem expandLoop_eq (secret info : List Nat) (hs : Octets secret) (hi : Octets info) (last : Nat)
    (hlast : last ≤ 255) :
    ∀ (fuel counter : Nat) (bytes : List Nat), 1 ≤ counter → counter ≤ last → last + 1 ≤ counter + fuel →
      expandLoop secret info last fuel counter (T secret info (counter - 1)) bytes =
        some (bytes ++ (List.range' counter (last + 1 - counter)).flatMap fun i => T secret info i)
  | 0, counter, _, _, h2, h3 => by omega
  | fuel + 1, counter, bytes, h1, h2, h3 => by
    have hT : hmac256 secret (T secret info (counter - 1) ++ info ++ [counter]) = T secret info counter := by
      rw [hmac256_eq _ _ hs (octets_append (octets_append (T_octets _ _ _) hi) (by
        intro b hb; rw [List.mem_singleton.mp hb]; omega))]
      obtain ⟨c, rfl⟩ : ∃ c, counter = c + 1 := ⟨counter - 1, by omega⟩
      rfl
    simp only [expandLoop, if_pos h2, hT]
    by_cases e : counter = last
    · rw [if_pos e]; subst e
      rw [(by omega : counter + 1 - counter = 1)]; simp
    · rw [if_neg e, if_pos (by omega)]
      have := expandLoop_eq secret info hs hi last hlast fuel (counter + 1) (bytes ++ T secret info counter)
        (by omega) (by omega) (by omega)
      rw [Nat.add_sub_cancel] at this
      rw [this, (by omega : last + 1 - counter = (last + 1 - (counter + 1)) + 1), List.range'_succ]
      simp

/-- **The Brava HKDF-Expand is RFC 5869 HKDF-Expand** for a 32-octet PRK
and every output length the type `KeyOutputLength` (`0..8160`) admits. -/
theorem expand_eq (secret info : List Nat) (hs : Octets secret) (hi : Octets info)
    (hlen : secret.length = 32) (length : Nat) (hL : length ≤ 32 * 255) :
    expand secret info length = HmacSpec.expand secret info length := by
  unfold expand HmacSpec.expand maxLength L
  rw [if_neg (by omega), if_pos (by omega), if_pos (by omega)]
  have hN : (length + 32 - 1) / 32 ≤ 255 := by omega
  generalize hn : (length + 32 - 1) / 32 = N at hN
  by_cases h0 : N = 0
  · subst h0
    simp [expandLoop]
  · have := expandLoop_eq secret info hs hi N hN 256 1 [] (by omega) (by omega) (by omega)
    rw [(by rfl : T secret info (1 - 1) = []), (by omega : N + 1 - 1 = N)] at this
    rw [this, List.range'_eq_map_range, List.flatMap_map]
    simp only [Option.map_some, List.nil_append]
    congr 2
    simp only [Nat.add_comm 1]

theorem T_length (prk info : List Nat) (i : Nat) : (T prk info (i + 1)).length = 32 := hmac_length _ _

/-- R-17-CRYPTO-4: every length up to `255 * 32` yields exactly that many octets. -/
theorem expand_length (prk info : List Nat) (length : Nat) (hL : length ≤ 32 * 255) :
    ∃ okm, HmacSpec.expand prk info length = some okm ∧ okm.length = length := by
  unfold HmacSpec.expand maxLength L
  rw [if_pos (by omega)]
  refine ⟨_, rfl, ?_⟩
  rw [List.length_take, List.length_flatMap]
  have : ∀ n, (List.map (fun i => (T prk info (i + 1)).length) (List.range n)).sum = 32 * n := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih]; simp [T_length]; omega
  rw [this]; omega

/-- Over the bound the RFC refuses; the Brava type `KeyOutputLength` cannot
carry such a length (R-17-CRYPTO-4). -/
theorem expand_over (prk info : List Nat) (length : Nat) (hL : 32 * 255 < length) :
    HmacSpec.expand prk info length = none := by
  unfold HmacSpec.expand maxLength L; rw [if_neg (by omega)]

/-- The source refuses a secret that is not 32 octets (RFC 5869 asks
for at least `HashLen`; TLS 1.3 secrets are exactly `HashLen`). -/
theorem expand_wrong_secret (secret info : List Nat) (length : Nat) (h : secret.length ≠ 32) :
    expand secret info length = none := by
  unfold expand; rw [if_pos h]

end NetCrypto.HmacImpl
