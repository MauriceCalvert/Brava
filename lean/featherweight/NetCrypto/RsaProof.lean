import NetCrypto.RsaImpl

/-!
`NetRsa` (model `RsaImpl`) against RFC 8017 (`RsaSpec`): the key checks,
RSASSA-PKCS1-V1_5-VERIFY and RSASSA-PSS-VERIFY with SHA-256, for every
input. See `RsaImpl` for the statement of the results.
-/
namespace NetCrypto.RsaProof

open NetCrypto.P256Words NetCrypto.P256Domain NetCrypto.P256Scalar NetCrypto.P256Encode
open NetCrypto.MontgomeryRing NetCrypto.MontgomeryBytes NetCrypto.MontgomeryImpl
open NetCrypto.Sha256Impl NetCrypto.HmacImpl NetCrypto.RsaImpl

/-! ### Bit lengths -/

theorem log2_unique (x a : Nat) (h1 : 2 ^ a ≤ x) (h2 : x < 2 ^ (a + 1)) : Nat.log2 x = a := by
  have hx : x ≠ 0 := by have := Nat.one_le_two_pow (n := a); omega
  have l1 := Nat.log2_self_le hx
  have l2 := Nat.lt_log2_self (n := x)
  rcases Nat.lt_trichotomy (Nat.log2 x) a with h | h | h
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) (show Nat.log2 x + 1 ≤ a by omega); omega
  · exact h
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) (show a + 1 ≤ Nat.log2 x by omega); omega

/-- The high bits of the first octet. -/
def highBits (first : Nat) : Nat :=
  (List.range' 2 7).foldl (fun hb i => if first >>> (i - 1) ≠ 0 then i else hb) 1

theorem highBits_bounds : ∀ f, f < 256 → 0 < f →
    1 ≤ highBits f ∧ highBits f ≤ 8 ∧ 2 ^ (highBits f - 1) ≤ f ∧ f < 2 ^ highBits f := by
  decide +kernel

theorem bytesValue_singleton (x : Nat) : bytesValue [x] = x := by simp [bytesValue]

theorem pow256 (r : Nat) : (256 : Nat) ^ r = 2 ^ (8 * r) := by
  rw [Nat.pow_mul]

/-- A minimal octet string with a nonzero first octet: value bounds, bit
length and octet length. -/
theorem modulus_facts (b : Nat) (rest : List Nat) (octets : ∀ o ∈ b :: rest, o < 256) (hb : b ≠ 0) :
    bitLength (b :: rest) (b :: rest).length = RsaSpec.modBits (bytesValue (b :: rest)) ∧
      RsaSpec.octetLength (bytesValue (b :: rest)) = (b :: rest).length ∧
      2 ^ (bitLength (b :: rest) (b :: rest).length - 1) ≤ bytesValue (b :: rest) ∧
      bytesValue (b :: rest) < 2 ^ bitLength (b :: rest) (b :: rest).length ∧
      2 ^ (8 * rest.length) ≤ bytesValue (b :: rest) ∧ bytesValue (b :: rest) < 2 ^ (8 * (rest.length + 1)) := by
  have bo : b < 256 := octets b (by simp)
  obtain ⟨h1, h8, hlo, hhi⟩ := highBits_bounds b bo (by omega)
  have hv := bytesValue_append [b] rest
  simp only [List.singleton_append, bytesValue_singleton] at hv
  have hr := bytesValue_lt rest (fun o h => octets o (by simp [h]))
  have hbl : bitLength (b :: rest) (b :: rest).length = 8 * rest.length + highBits b := by
    simp only [bitLength, bitCount, List.head?_cons, List.length_cons]
    show (rest.length + 1 - 1) * 8 + highBits b = _
    omega
  rw [pow256] at hv hr
  generalize bytesValue rest = v at hv hr
  generalize hp : 2 ^ (8 * rest.length) = P at hv hr
  have hP : 0 < P := by rw [← hp]; exact Nat.two_pow_pos _
  have lo : 2 ^ (8 * rest.length + highBits b - 1) ≤ bytesValue (b :: rest) := by
    rw [show 8 * rest.length + highBits b - 1 = 8 * rest.length + (highBits b - 1) by omega, Nat.pow_add, hp, hv]
    have := Nat.mul_le_mul_left P hlo
    rw [Nat.mul_comm P b] at this; omega
  have hi : bytesValue (b :: rest) < 2 ^ (8 * rest.length + highBits b) := by
    rw [Nat.pow_add, hp, hv]
    have := Nat.mul_le_mul_left P (show b + 1 ≤ 2 ^ highBits b by omega)
    rw [Nat.mul_add, Nat.mul_one] at this
    rw [Nat.mul_comm b P]; omega
  have hlog : Nat.log2 (bytesValue (b :: rest)) = 8 * rest.length + highBits b - 1 :=
    log2_unique _ _ lo (by rw [show 8 * rest.length + highBits b - 1 + 1 = 8 * rest.length + highBits b by omega]; exact hi)
  have up : 2 ^ (8 * rest.length + highBits b) ≤ 2 ^ (8 * (rest.length + 1)) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have down : 2 ^ (8 * rest.length) ≤ 2 ^ (8 * rest.length + highBits b - 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hbl, RsaSpec.modBits, hlog]; omega
  · rw [RsaSpec.octetLength, hlog, List.length_cons]; omega
  · rw [hbl]; exact lo
  · rw [hbl]; exact hi
  · omega
  · omega

/-! ### The exponent -/

theorem exponent_facts (E : List Nat) (octets : ∀ o ∈ E, o < 256) (ne : E ≠ [])
    (minimal : E.length ≤ 1 ∨ E.headD 0 ≠ 0) :
    ∃ last, E.getLast? = some last ∧ bytesValue E % 2 = last % 2 ∧
      (E.length ≤ 4 ↔ bytesValue E < 2 ^ 32) ∧ ((E.length = 1 ∧ last < 3) ↔ bytesValue E < 3) := by
  obtain ⟨init, last, rfl⟩ : ∃ init last, E = init ++ [last] := by
    rcases List.eq_nil_or_concat E with h | ⟨L, b, h⟩
    · exact absurd h ne
    · exact ⟨L, b, by rw [h, List.concat_eq_append]⟩
  refine ⟨last, by simp, ?_, ?_, ?_⟩
  · rw [bytesValue_append, bytesValue_singleton]; simp only [List.length_singleton, Nat.pow_one]; omega
  · have hl := bytesValue_lt (init ++ [last]) octets
    constructor
    · intro h
      have := Nat.pow_le_pow_right (by decide : 0 < 256) h
      have : (256 : Nat) ^ 4 = 2 ^ 32 := by decide
      omega
    · intro h
      rcases minimal with m | m
      · omega
      · obtain ⟨b, rest, hbr⟩ : ∃ b rest, init ++ [last] = b :: rest := by
          cases init with
          | nil => exact ⟨last, [], rfl⟩
          | cons b rest => exact ⟨b, rest ++ [last], rfl⟩
        rw [hbr] at h m ⊢
        have := bytesValue_ge b rest m
        rcases Nat.lt_or_ge rest.length 4 with hr | hr
        · simp only [List.length_cons]; omega
        · have := Nat.pow_le_pow_right (by decide : 0 < 256) hr
          have : (256 : Nat) ^ 4 = 2 ^ 32 := by decide
          omega
  · cases init with
    | nil => simp [bytesValue_singleton]
    | cons b rest =>
      have m : b ≠ 0 := by
        rcases minimal with m | m
        · simp at m
        · simpa using m
      have := bytesValue_ge b (rest ++ [last]) m
      have : 256 ≤ (256 : Nat) ^ (rest ++ [last]).length :=
        Nat.le_self_pow (by simp) _
      simp only [List.cons_append, List.length_cons, List.length_append, List.length_singleton]
      constructor
      · intro h; omega
      · intro h; omega

/-! ### The key -/

theorem decide_ne_iff {p : Prop} [Decidable p] : (p → False) ↔ ¬p := Iff.rfl

/-- What `rsa_public_key` establishes about a key it returns. -/
structure KeyFacts (M E : List Nat) (k : Key) : Prop where
  good : Good k.ring (bytesValue M)
  exponent : k.exponent = E
  octets : k.octets = M.length
  octetLength : RsaSpec.octetLength (bytesValue M) = M.length
  bits : k.bits = RsaSpec.modBits (bytesValue M)
  width : k.ring.width = (M.length + 3) / 4
  floor : 2 ^ 2047 ≤ bytesValue M
  long : 1 ≤ M.length ∧ M.length ≤ 1024
  bitsBound : 2 ^ (k.bits - 1) ≤ bytesValue M ∧ bytesValue M < 2 ^ k.bits

theorem rsaKey_facts (M E : List Nat) (mo : ∀ o ∈ M, o < 256) (eo : ∀ o ∈ E, o < 256)
    (mmin : M.length ≤ 1 ∨ M.headD 0 ≠ 0) (emin : E.length ≤ 1 ∨ E.headD 0 ≠ 0) :
    ((rsaKey M E).isSome ↔ RsaSpec.ProfileKey ⟨bytesValue M, bytesValue E⟩) ∧
      ∀ k, rsaKey M E = some k → KeyFacts M E k := by
  unfold rsaKey RsaSpec.ProfileKey
  dsimp only
  -- the modulus is a nonempty minimal string, or the key is not in the profile
  by_cases pre : E.length = 0 ∨ M.length = 0
  · rw [if_pos pre]
    refine ⟨?_, by simp⟩
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    rintro ⟨fl, _, _, e3, _, eodd, _⟩
    rcases pre with p | p
    · rw [List.length_eq_zero_iff.mp p] at e3; simp [bytesValue] at e3
    · rw [List.length_eq_zero_iff.mp p] at fl; simp [bytesValue] at fl
  rw [if_neg pre]
  have ene : E ≠ [] := by intro h; rw [h] at pre; simp at pre
  obtain ⟨last, hlast, epar, e32, e3⟩ := exponent_facts E eo ene emin
  by_cases el : 4 < E.length
  · rw [if_pos el]
    refine ⟨?_, by simp⟩
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    rintro ⟨_, _, _, _, _, _, small⟩
    exact absurd (e32.mpr small) (by omega)
  rw [if_neg el, hlast]
  dsimp only
  have ebound : bytesValue E < 2 ^ 32 := e32.mp (by omega)
  have hand : last &&& 1 = last % 2 := headD_and_one last
  rw [hand]
  by_cases ec : last % 2 = 0 ∨ (E.length = 1 ∧ last < 3)
  · rw [if_pos ec]
    refine ⟨?_, by simp⟩
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    rintro ⟨_, _, _, e3', _, eodd, _⟩
    rcases ec with c | c
    · omega
    · exact absurd (e3.mp c) (by omega)
  rw [if_neg ec]
  have eodd : bytesValue E % 2 = 1 := by omega
  have ege3 : 3 ≤ bytesValue E := by
    by_cases h : bytesValue E < 3
    · exact absurd (e3.mpr h) (fun c => ec (Or.inr c))
    · omega
  -- the modulus
  obtain ⟨b, rest, rfl⟩ : ∃ b rest, M = b :: rest := by
    cases M with
    | nil => simp at pre
    | cons b rest => exact ⟨b, rest, rfl⟩
  by_cases mlen : (b :: rest).length < 1 ∨ 1024 < (b :: rest).length
  · rw [if_pos mlen]
    refine ⟨?_, by simp⟩
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    rintro ⟨_, top, _⟩
    have hb : b ≠ 0 := by
      intro h0
      rcases mmin with m | m
      · simp only [List.length_cons] at m mlen; omega
      · simp [h0] at m
    obtain ⟨_, _, _, _, ge, _⟩ := modulus_facts b rest mo hb
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 8192 ≤ 8 * rest.length by simp at mlen; omega)
    omega
  rw [if_neg mlen]
  -- b = 0: then M = [0], of bit length 1
  by_cases hb : b = 0
  · subst hb
    have rnil : rest = [] := by
      rcases mmin with m | m
      · simp at m; exact m
      · simp at m
    subst rnil
    have : bitLength [0] [0].length = 1 := by decide
    rw [this, if_pos (by decide)]
    refine ⟨?_, by simp⟩
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    rintro ⟨fl, _⟩
    simp [bytesValue] at fl
  obtain ⟨hbits, hoct, blo, bhi, vlo, vhi⟩ := modulus_facts b rest mo hb
  by_cases floor : bitLength (b :: rest) (b :: rest).length < 2048
  · rw [if_pos floor]
    refine ⟨?_, by simp⟩
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    rintro ⟨fl, _⟩
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show bitLength (b :: rest) (b :: rest).length ≤ 2047 by omega)
    omega
  rw [if_neg floor]
  have mfloor : 2 ^ 2047 ≤ bytesValue (b :: rest) :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) blo
  have mtop : bytesValue (b :: rest) < 2 ^ 8192 :=
    Nat.lt_of_lt_of_le vhi (Nat.pow_le_pow_right (by decide) (by simp at mlen; omega))
  have msome := montgomery_some (b :: rest) mo
  cases hm : montgomery (b :: rest) with
  | none =>
    refine ⟨?_, by simp⟩
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    rintro ⟨_, _, modd, _⟩
    rw [hm] at msome
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff] at msome
    apply msome
    refine ⟨by simp, by simp only [List.length_cons] at mlen ⊢; omega, by simpa using hb, modd, ?_⟩
    have : 1 < 2 ^ 2047 := Nat.one_lt_two_pow (by decide)
    omega
  | some r =>
    dsimp only
    obtain ⟨good, rw⟩ := montgomery_good (b :: rest) mo r hm
    obtain ⟨fiff, _⟩ := fromBytes_spec r _ good E eo
    have modd : bytesValue (b :: rest) % 2 = 1 := by
      have := (msome.mp (by rw [hm]; rfl)); exact this.2.2.2.1
    cases hf : fromBytes r E with
    | none =>
      refine ⟨?_, by simp⟩
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
      rintro ⟨_, _, _, _, elt, _⟩
      rw [hf] at fiff
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff] at fiff
      exact fiff ⟨by rw [rw]; omega, elt⟩
    | some _ =>
      have elt : bytesValue E < bytesValue (b :: rest) := (fiff.mp (by rw [hf]; rfl)).2
      refine ⟨by simp only [Option.isSome_some, true_iff]; exact ⟨mfloor, mtop, modd, ege3, elt, eodd, ebound⟩, ?_⟩
      intro k hk
      simp only [Option.some.injEq] at hk
      subst hk
      exact ⟨good, rfl, rfl, hoct, hbits, rw, mfloor, by simp at mlen ⊢; omega, blo, bhi⟩

/-- `rsa_public_key` (after the DER reads) accepts exactly the minimal
encodings of a profile key. The hypotheses are what `unsigned_integer`
returns: octets, without a leading zero octet unless the value is zero. -/
theorem rsaKey_spec (M E : List Nat) (mo : ∀ o ∈ M, o < 256) (eo : ∀ o ∈ E, o < 256)
    (mmin : M.length ≤ 1 ∨ M.headD 0 ≠ 0) (emin : E.length ≤ 1 ∨ E.headD 0 ≠ 0) :
    (rsaKey M E).isSome ↔ RsaSpec.ProfileKey ⟨bytesValue M, bytesValue E⟩ :=
  (rsaKey_facts M E mo eo mmin emin).1

/-! ### The public operation -/

theorem digits_eq (x n : Nat) : RsaSpec.digits x n = i2ospDigits x n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [RsaSpec.digits, i2ospDigits, ih]

theorem i2osp_eq (x n : Nat) : RsaSpec.i2osp x n = MontgomeryImpl.i2osp x n := by
  simp only [RsaSpec.i2osp, MontgomeryImpl.i2osp, digits_eq]

theorem os2ip_eq' (X : List Nat) : RsaSpec.os2ip X = bytesValue X := by
  rw [← os2ip_eq]; rfl

theorem i2osp_some (x n : Nat) (h : x < 256 ^ n) : RsaSpec.i2osp x n = some (RsaSpec.digits x n) := by
  unfold RsaSpec.i2osp; rw [if_neg (by omega)]

/-- `public_operation`: RSAVP1 then I2OSP, for any output size up to the
key's octets. -/
theorem publicOperation_eq (M E : List Nat) (k : Key) (kf : KeyFacts M E k) (eo : ∀ o ∈ E, o < 256)
    (S : List Nat) (so : ∀ o ∈ S, o < 256) (size : Nat) (hs : size ≤ k.octets) :
    publicOperation k S size =
      if S.length ≠ k.octets then none
      else match RsaSpec.rsavp1 ⟨bytesValue M, bytesValue E⟩ (RsaSpec.os2ip S) with
        | none => none
        | some x => RsaSpec.i2osp x size := by
  unfold publicOperation
  by_cases hl : S.length ≠ k.octets
  · rw [if_pos hl, if_pos hl]
  rw [if_neg hl, if_neg hl]
  have hl' : S.length = k.octets := by omega
  obtain ⟨piff, prep⟩ := powerFromBytes_spec k.ring _ kf.good S k.exponent so (kf.exponent ▸ eo)
  have fit : S.length ≤ 4 * k.ring.width := by rw [kf.width, hl', kf.octets]; omega
  unfold RsaSpec.rsavp1
  rw [os2ip_eq']
  dsimp only
  cases hp : powerFromBytes k.ring S k.exponent with
  | none =>
    rw [hp] at piff
    have : ¬ bytesValue S < bytesValue M := by
      intro h; have := piff.mpr ⟨fit, h⟩; simp at this
    rw [if_neg this]
  | some res =>
    have lt : bytesValue S < bytesValue M := (piff.mp (by rw [hp]; rfl)).2
    rw [if_pos lt]
    dsimp only
    obtain ⟨g, gm, gf, gw, rep⟩ := prep res hp
    rw [toBytes_spec k.ring _ kf.good res _ g gm gf gw rep size (by rw [kf.width]; have := kf.octets; omega),
      i2osp_eq, kf.exponent]

/-! ### PKCS #1 v1.5 -/

theorem flatten_replicate (n a : Nat) : (List.replicate n [a]).flatten = List.replicate n a := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

theorem bool_eq_of_iff {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

theorem constantTimeEqual_beq (a b : List Nat) : constantTimeEqual a b = (a == b) :=
  bool_eq_of_iff (by rw [constantTimeEqual_iff, beq_iff_eq])

theorem key_bound (M E : List Nat) (k : Key) (kf : KeyFacts M E k) :
    bytesValue M ≤ 256 ^ k.octets := by
  have := kf.bitsBound.2
  have hb : k.bits ≤ 8 * k.octets := by
    rw [kf.bits, kf.octets, ← kf.octetLength, RsaSpec.octetLength, RsaSpec.modBits]; omega
  have := Nat.pow_le_pow_right (by decide : 0 < 2) hb
  rw [pow256]; omega

/-- `verify_pkcs1_sha256` is RSASSA-PKCS1-V1_5-VERIFY with SHA-256. -/
theorem verifyPkcs1_eq (M E : List Nat) (k : Key) (kf : KeyFacts M E k) (eo : ∀ o ∈ E, o < 256)
    (message S : List Nat) (mo : ∀ o ∈ message, o < 256) (so : ∀ o ∈ S, o < 256) :
    verifyPkcs1 k message S = RsaSpec.rsassaPkcs1Verify ⟨bytesValue M, bytesValue E⟩ message S := by
  have hT : (SHA256_DIGEST_INFO ++ Sha256Spec.sha256 message).length = 51 := by
    simp [SHA256_DIGEST_INFO, sha256_length]
  have hk : RsaSpec.octetLength (bytesValue M) = k.octets := by rw [kf.octetLength, kf.octets]
  unfold verifyPkcs1 RsaSpec.rsassaPkcs1Verify RsaSpec.emsaPkcs1Encode
  simp only [sha256Bytes_eq message mo, hk]
  rw [show RsaSpec.sha256Prefix = SHA256_DIGEST_INFO from rfl, hT]
  rw [publicOperation_eq M E k kf eo S so k.octets (Nat.le_refl _)]
  by_cases hl : S.length = k.octets
  case neg => simp [hl]
  simp only [hl, ne_eq, not_true_eq_false, if_false]
  unfold RsaSpec.rsavp1
  by_cases lt : RsaSpec.os2ip S < bytesValue M
  · simp only [lt, if_true]
    have bound : RsaSpec.os2ip S ^ bytesValue E % bytesValue M < 256 ^ k.octets :=
      Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (key_bound M E k kf)
    rw [i2osp_some _ _ bound]
    by_cases short : k.octets < 51 + 3 + 8
    · rw [if_pos short, if_pos (by omega)]
    · rw [if_neg short, if_neg (by omega)]
      simp only [constantTimeEqual_beq, flatten_replicate]
  · simp [lt]

/-! ### PSS -/

theorem and_mask (f z : Nat) (hz : z < 8) : f &&& (0xFF >>> z) = f % 2 ^ (8 - z) := by
  have : 0xFF >>> z = 2 ^ (8 - z) - 1 := by
    have : ∀ z < 8, 0xFF >>> z = 2 ^ (8 - z) - 1 := by decide
    exact this z hz
  rw [this, Nat.and_two_pow_sub_one_eq_mod]

theorem mod_eq_self_iff (f P : Nat) (hP : 0 < P) : f % P = f ↔ f / P = 0 := by
  have := Nat.div_add_mod f P
  constructor
  · intro h; rw [h] at this
    have : P * (f / P) = 0 := by omega
    rcases Nat.mul_eq_zero.mp this with h | h <;> omega
  · intro h; rw [h] at this; omega

theorem foldl_append_flatMap {α β} (f : α → List β) (L : List α) (acc : List β) :
    L.foldl (fun a x => a ++ f x) acc = acc ++ L.flatMap f := by
  induction L generalizing acc with
  | nil => simp
  | cons x L ih => simp [ih, List.append_assoc]

theorem and255 (x : Nat) : x &&& 255 = x % 256 := Nat.and_two_pow_sub_one_eq_mod x 8

theorem counterOctets_eq (i : Nat) : counterOctets i = RsaSpec.digits i 4 := by
  simp only [counterOctets, RsaSpec.digits, and255, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
  rfl

theorem counterOctets_octets (i : Nat) : ∀ o ∈ counterOctets i, o < 256 := by
  simp only [counterOctets, and255, List.mem_cons, List.not_mem_nil, or_false]
  rintro o (h | h | h | h) <;> subst h <;> exact Nat.mod_lt _ (by decide)

theorem mgf1_eq (seed : List Nat) (so : ∀ o ∈ seed, o < 256) (size : Nat) (hs : size ≤ 2 ^ 32 * 32) :
    RsaSpec.mgf1 seed size = some (mgf1 seed size) := by
  have same : ∀ i, Sha256Spec.sha256 (seed ++ RsaSpec.digits i 4) = sha256Bytes (seed ++ counterOctets i) := by
    intro i
    rw [sha256Bytes_eq _ (by
      intro o h
      rcases List.mem_append.mp h with h | h
      · exact so o h
      · exact counterOctets_octets i o h), counterOctets_eq]
  unfold RsaSpec.mgf1 mgf1 mgf1Blocks
  rw [if_neg (show ¬ (2 ^ 32 * RsaSpec.hLen < size) by simp only [RsaSpec.hLen]; omega)]
  simp only [RsaSpec.hLen, foldl_append_flatMap, List.nil_append, same]

theorem mgf1_length (seed : List Nat) (so : ∀ o ∈ seed, o < 256) (size : Nat) :
    (mgf1 seed size).length = size := by
  have sha256Bytes_length : ∀ i, (sha256Bytes (seed ++ counterOctets i)).length = 32 := by
    intro i
    rw [sha256Bytes_eq _ (by
      intro o h
      rcases List.mem_append.mp h with h | h
      · exact so o h
      · exact counterOctets_octets i o h), sha256_length]
  unfold mgf1 mgf1Blocks
  simp only [foldl_append_flatMap, List.nil_append, List.length_take]
  have : ∀ n, ((List.range n).flatMap fun i => sha256Bytes (seed ++ counterOctets i)).length = 32 * n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih]
      simp [sha256Bytes_length]
      omega
  rw [this]; omega

/-- A fold that either fails or appends a piece at each element. -/
theorem fold_check {α} (step : Option (List α) → Nat → Option (List α)) (ok : Nat → Prop) [DecidablePred ok]
    (f : Nat → List α) (L : List Nat) (hn : ∀ i, step none i = none)
    (h : ∀ i ∈ L, ∀ s, step (some s) i = if ok i then some (s ++ f i) else none) (acc : List α) :
    L.foldl step (some acc) = if (∀ i ∈ L, ok i) then some (acc ++ L.flatMap f) else none := by
  have stay : ∀ (L : List Nat), L.foldl step none = none := by
    intro L; induction L with
    | nil => rfl
    | cons i L ih => simp only [List.foldl_cons, hn, ih]
  induction L generalizing acc with
  | nil => simp
  | cons i L ih =>
    rw [List.foldl_cons, h i (by simp) acc]
    by_cases hi : ok i
    · rw [if_pos hi, ih (fun j hj => h j (by simp [hj])) (acc ++ f i)]
      simp only [List.mem_cons, forall_eq_or_imp, hi, true_and, List.flatMap_cons, List.append_assoc]
    · rw [if_neg hi, stay]
      simp [hi]

theorem take_all_zero (L : List Nat) (p : Nat) (hp : p ≤ L.length) :
    (L.take p).any (fun x => decide (x ≠ 0)) = false ↔ ∀ j < p, L.getD j 0 = 0 := by
  rw [List.any_eq_false]
  constructor
  · intro h j hj
    have hjl : j < L.length := by omega
    have := h L[j] (List.mem_iff_getElem.mpr ⟨j, by simp; omega, by simp⟩)
    simp only [decide_eq_true_eq] at this
    have := Decidable.of_not_not this
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl, this]
  · intro h x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    simp only [List.length_take] at hj
    have := h j (by omega)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show j < L.length by omega),
      Option.getD_some] at this
    simp [this]

theorem drop_eq_map (L : List Nat) (k : Nat) :
    (List.range' (k + 1) (L.length - k)).map (fun i => L.getD (i - 1) 0) = L.drop k := by
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp only [List.getElem_map, List.getElem_range', List.getElem_drop]
    simp only [List.length_map, List.length_range'] at h1
    simp [List.getD_eq_getElem?_getD, show k + 1 + n - 1 = k + n by omega,
      List.getElem?_eq_getElem (show k + n < L.length by omega)]

/-- The `verify_encoded_pss` loop, as a condition on DB and the salt it
collects. -/
theorem pss_loop (masked stream : List Nat) (mask ps : Nat) (DB : List Nat) (n : Nat)
    (hm : masked.length = n) (hs : stream.length = n) (hdb : DB.length = n) (hp : ps + 1 ≤ n)
    (dec : ∀ i, 1 ≤ i → i ≤ n → (if i = 1 then (masked.getD (i - 1) 0 ^^^ stream.getD (i - 1) 0) &&& mask
      else masked.getD (i - 1) 0 ^^^ stream.getD (i - 1) 0) = DB.getD (i - 1) 0) :
    (List.range' 1 n).foldl (pssStep masked stream mask ps) (some []) =
      if (∀ j < ps, DB.getD j 0 = 0) ∧ DB.getD ps 0 = 1 then some (DB.drop (ps + 1)) else none := by
  rw [fold_check (pssStep masked stream mask ps)
    (fun i => (i ≤ ps → DB.getD (i - 1) 0 = 0) ∧ (i = ps + 1 → DB.getD (i - 1) 0 = 1))
    (fun i => if i ≤ ps + 1 then [] else [DB.getD (i - 1) 0]) _ (fun _ => rfl)]
  · have range_split : List.range' 1 n = List.range' 1 (ps + 1) ++ List.range' (ps + 2) (n - (ps + 1)) := by
      rw [show ps + 2 = 1 + (ps + 1) by omega, List.range'_append_1]; congr 1; omega
    have ok_iff : (∀ i ∈ List.range' 1 n, (i ≤ ps → DB.getD (i - 1) 0 = 0) ∧
        (i = ps + 1 → DB.getD (i - 1) 0 = 1)) ↔ (∀ j < ps, DB.getD j 0 = 0) ∧ DB.getD ps 0 = 1 := by
      simp only [List.mem_range']
      constructor
      · intro h
        refine ⟨fun j hj => ?_, ?_⟩
        · have := (h (j + 1) ⟨j, by omega, by omega⟩).1 (by omega); simpa using this
        · have := (h (ps + 1) ⟨ps, by omega, by omega⟩).2 rfl; simpa using this
      · rintro ⟨h0, h1⟩ i ⟨j, hj, rfl⟩
        refine ⟨fun hi => ?_, fun hi => ?_⟩
        · have := h0 j (by omega); simpa [Nat.add_comm] using this
        · have : j = ps := by omega
          subst this; simpa [Nat.add_comm] using h1
    have flat : (List.range' 1 n).flatMap (fun i => if i ≤ ps + 1 then [] else [DB.getD (i - 1) 0]) =
        DB.drop (ps + 1) := by
      rw [range_split, List.flatMap_append]
      have first : (List.range' 1 (ps + 1)).flatMap
          (fun i => if i ≤ ps + 1 then ([] : List Nat) else [DB.getD (i - 1) 0]) = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro i hi
        simp only [List.mem_range'] at hi
        rw [if_pos (by omega)]
      rw [first, List.nil_append, ← drop_eq_map DB (ps + 1), hdb, show ps + 1 + 1 = ps + 2 by omega,
        List.flatMap_eq_foldl]
      have : ∀ (L : List Nat), (∀ i ∈ L, ps + 2 ≤ i) → ∀ acc,
          L.foldl (fun acc i => acc ++ if i ≤ ps + 1 then [] else [DB.getD (i - 1) 0]) acc =
            acc ++ L.map (fun i => DB.getD (i - 1) 0) := by
        intro L
        induction L with
        | nil => simp
        | cons i L ih =>
          intro hL acc
          rw [List.foldl_cons, if_neg (by have := hL i (by simp); omega),
            ih (fun j hj => hL j (by simp [hj]))]
          simp
      rw [this _ (by intro i hi; simp only [List.mem_range'] at hi; omega), List.nil_append]
    rw [flat, List.nil_append]
    by_cases hc : (∀ j < ps, DB.getD j 0 = 0) ∧ DB.getD ps 0 = 1
    · rw [if_pos (ok_iff.mpr hc), if_pos hc]
    · rw [if_neg (fun h => hc (ok_iff.mp h)), if_neg hc]
  · intro i hi s
    simp only [List.mem_range'] at hi
    obtain ⟨j, hj, rfl⟩ := hi
    rw [Nat.one_mul]
    have h1 : (1 + j - 1) < masked.length := by omega
    have h2 : (1 + j - 1) < stream.length := by omega
    have d := dec (1 + j) (by omega) (by omega)
    simp only [pssStep, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
      Option.getD_some] at d
    rw [d]
    by_cases a : 1 + j ≤ ps
    · simp [a, show 1 + j ≤ ps + 1 by omega, show ¬ (1 + j = ps + 1) by omega]
    · by_cases b : 1 + j = ps + 1
      · simp [a, b, show ¬ (ps + 1 ≤ ps) by omega]
      · simp [a, b, show ¬ (1 + j ≤ ps + 1) by omega, List.getD_eq_getElem?_getD]

theorem mgf1_octets (seed : List Nat) (so : ∀ o ∈ seed, o < 256) (size : Nat) :
    ∀ o ∈ mgf1 seed size, o < 256 := by
  unfold mgf1 mgf1Blocks
  simp only [foldl_append_flatMap, List.nil_append]
  intro o h
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp (List.mem_of_mem_take h)
  rw [sha256Bytes_eq _ (by
    intro o h
    rcases List.mem_append.mp h with h | h
    · exact so o h
    · exact counterOctets_octets i o h)] at hi
  exact sha256_octets _ o hi

theorem xor_getD (a b : List Nat) (j : Nat) (ha : j < a.length) (hb : j < b.length) :
    (RsaSpec.xorOctets a b).getD j 0 = a.getD j 0 ^^^ b.getD j 0 := by
  simp [RsaSpec.xorOctets, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha,
    List.getElem?_eq_getElem hb, List.getElem?_zipWith]

/-- `verify_encoded_pss` is EMSA-PSS-VERIFY with SHA-256, MGF1-SHA-256 and
a 32-octet salt, for an encoded message of `emLen` octets. -/
theorem verifyEncodedPss_eq (EM msg : List Nat) (emBits : Nat) (hlen : EM.length = (emBits + 7) / 8)
    (eo : ∀ o ∈ EM, o < 256) (mo : ∀ o ∈ msg, o < 256) (big : 66 ≤ EM.length) (small : EM.length ≤ 1024) :
    verifyEncodedPss EM msg (8 * EM.length - emBits) = RsaSpec.emsaPssVerify msg EM emBits := by
  have zb : 8 * EM.length - emBits < 8 := by omega
  unfold verifyEncodedPss RsaSpec.emsaPssVerify
  dsimp only
  rw [show RsaSpec.hLen = 32 from rfl, show RsaSpec.sLen = 32 from rfl, ← hlen]
  rw [if_neg (show ¬(EM.length < 32 + 32 + 2 ∨ 8 ≤ 8 * EM.length - emBits) by omega),
    if_neg (show ¬(EM.length < 32 + 32 + 2) by omega)]
  by_cases ht : EM.getLast? ≠ some 0xBC
  · rw [if_pos ht, if_pos ht]
  rw [if_neg ht, if_neg ht]
  generalize hB : EM.length - 32 - 1 = B
  have hBv : 33 ≤ B := by omega
  have mlen : (EM.take B).length = B := by simp; omega
  have hlen' : ((EM.drop B).take 32).length = 32 := by simp; omega
  have Hoct : ∀ o ∈ (EM.drop B).take 32, o < 256 :=
    fun o h => eo o (List.mem_of_mem_drop (List.mem_of_mem_take h))
  have Moct : ∀ o ∈ EM.take B, o < 256 := fun o h => eo o (List.mem_of_mem_take h)
  generalize hMK : EM.take B = masked at mlen Moct
  generalize hHH : (EM.drop B).take 32 = H at hlen' Hoct
  generalize hz : 8 * EM.length - emBits = z at zb
  cases masked with
  | nil => simp at mlen; omega
  | cons first rest =>
  rw [List.headD_cons]
  dsimp only [List.head?_cons]
  rw [and_mask first z zb]
  have fP : 0 < 2 ^ (8 - z) := Nat.two_pow_pos _
  by_cases fc : first % 2 ^ (8 - z) ≠ first
  · rw [if_pos fc, if_pos (by intro h; exact fc ((mod_eq_self_iff _ _ fP).mpr h))]
  rw [if_neg fc, if_neg (by intro h; exact h ((mod_eq_self_iff _ _ fP).mp (by omega)))]
  rw [mgf1_eq H Hoct B (by omega)]
  dsimp only
  generalize hS : mgf1 H B = stream
  have slen : stream.length = B := by rw [← hS]; exact mgf1_length H Hoct B
  have soct : ∀ o ∈ stream, o < 256 := by rw [← hS]; exact mgf1_octets H Hoct B
  generalize hD0 : RsaSpec.xorOctets (first :: rest) stream = DB0
  have d0len : DB0.length = B := by rw [← hD0]; simp [RsaSpec.xorOctets]; simp at mlen; omega
  generalize hDB : (DB0.headD 0 % 2 ^ (8 - z)) :: DB0.tail = DB
  have dblen : DB.length = B := by
    rw [← hDB]; cases DB0 with
    | nil => simp at d0len; omega
    | cons x xs => simp at d0len ⊢; omega
  rw [pss_loop (first :: rest) stream (0xFF >>> z) (B - 32 - 1) DB B mlen slen dblen (by omega) (by
    intro i i1 iB
    by_cases h1 : i = 1
    · subst h1
      rw [if_pos rfl, and_mask _ z zb, ← hDB]
      simp only [Nat.sub_self, List.getD_cons_zero]
      congr 1
      rw [← hD0]
      cases stream with
      | nil => simp at slen; omega
      | cons s ss => simp [RsaSpec.xorOctets]
    · rw [if_neg h1, ← hDB]
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
      simp only [show j + 2 - 1 = j + 1 by omega, List.getD_cons_succ]
      have t : DB0.tail.getD j 0 = DB0.getD (j + 1) 0 := by
        cases DB0 with
        | nil => simp at d0len; omega
        | cons x xs => simp
      rw [t, ← hD0, xor_getD _ _ _ (by simp at mlen ⊢; omega) (by omega)]
      simp)]
  have psEq : EM.length - 32 - 32 - 2 = B - 32 - 1 := by omega
  rw [psEq]
  have dbsub : DB.length - 32 = B - 32 - 1 + 1 := by omega
  by_cases cond : (∀ j < B - 32 - 1, DB.getD j 0 = 0) ∧ DB.getD (B - 32 - 1) 0 = 1
  · rw [if_pos cond]
    have anyF := (take_all_zero DB (B - 32 - 1) (by omega)).mpr cond.1
    rw [anyF, if_neg (by rw [Bool.false_or, decide_eq_true_eq]; exact fun h => h cond.2)]
    dsimp only
    rw [dbsub, sha256Bytes_eq msg mo, flatten_replicate, constantTimeEqual_beq]
    have saltOct : ∀ o ∈ DB.drop (B - 32 - 1 + 1), o < 256 := by
      intro o ho
      have ho := List.mem_of_mem_drop ho
      rw [← hDB] at ho
      rcases List.mem_cons.mp ho with h | h
      · rw [h]; exact Nat.lt_of_lt_of_le (Nat.mod_lt _ fP) (Nat.pow_le_pow_right (by decide : 0 < 2) (show 8 - z ≤ 8 by omega))
      · rw [← hD0] at h
        have h := List.mem_of_mem_tail h
        simp only [RsaSpec.xorOctets] at h
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp h
        simp only [List.getElem_zipWith]
        exact Nat.xor_lt_two_pow (n := 8) (Moct _ (List.getElem_mem _)) (soct _ (List.getElem_mem _))
    rw [sha256Bytes_eq _ (by
      intro o h
      simp only [List.mem_append, List.mem_replicate] at h
      rcases h with ((⟨_, rfl⟩ | h) | h)
      · decide
      · exact sha256_octets msg o h
      · exact saltOct o h)]
    exact bool_eq_of_iff (by simp only [beq_iff_eq]; exact eq_comm)
  · rw [if_neg cond]
    by_cases c1 : ∀ j < B - 32 - 1, DB.getD j 0 = 0
    · have : ¬ DB.getD (B - 32 - 1) 0 = 1 := fun h => cond ⟨c1, h⟩
      rw [if_pos (by rw [Bool.or_eq_true, decide_eq_true_eq]; exact Or.inr this)]
    · have anyT : (DB.take (B - 32 - 1)).any (fun x => decide (x ≠ 0)) = true := by
        cases h : (DB.take (B - 32 - 1)).any (fun x => decide (x ≠ 0))
        · exact absurd ((take_all_zero DB _ (by omega)).mp h) c1
        · rfl
      rw [if_pos (by rw [anyT]; rfl)]

/-- `verify_pss_sha256` is RSASSA-PSS-VERIFY with SHA-256, MGF1-SHA-256
and a 32-octet salt. -/
theorem verifyPss_eq (M E : List Nat) (k : Key) (kf : KeyFacts M E k) (eo : ∀ o ∈ E, o < 256)
    (message S : List Nat) (mo : ∀ o ∈ message, o < 256) (so : ∀ o ∈ S, o < 256) :
    verifyPss k message S = RsaSpec.rsassaPssVerify ⟨bytesValue M, bytesValue E⟩ message S := by
  have hk : RsaSpec.octetLength (bytesValue M) = k.octets := by rw [kf.octetLength, kf.octets]
  have hb : RsaSpec.modBits (bytesValue M) = k.bits := kf.bits.symm
  have bitsle : k.bits ≤ 8 * k.octets := by
    rw [kf.bits, kf.octets, ← kf.octetLength, RsaSpec.octetLength, RsaSpec.modBits]; omega
  have bitsge : 8 * k.octets ≤ k.bits + 7 := by
    rw [kf.bits, kf.octets, ← kf.octetLength, RsaSpec.octetLength, RsaSpec.modBits]; omega
  have b2048 : 2048 ≤ k.bits := by
    have := kf.bitsBound.2
    have f := kf.floor
    by_cases h : 2048 ≤ k.bits
    · exact h
    · have := Nat.pow_le_pow_right (by decide : 0 < 2) (show k.bits ≤ 2047 by omega)
      omega
  unfold verifyPss RsaSpec.rsassaPssVerify pssSize pssDiscarded
  simp only [hk, hb]
  generalize hsz : (k.bits - 1 + 8 - 1) / 8 = size
  have hsz' : (k.bits - 1 + 7) / 8 = size := by omega
  rw [hsz']
  have sizeLe : size ≤ k.octets := by omega
  rw [if_neg (show ¬ size < 32 + 32 + 2 by omega)]
  rw [publicOperation_eq M E k kf eo S so size sizeLe]
  by_cases hl : S.length = k.octets
  case neg => simp [hl]
  simp only [hl, ne_eq, not_true_eq_false, if_false]
  unfold RsaSpec.rsavp1
  by_cases lt : RsaSpec.os2ip S < bytesValue M
  · simp only [lt, if_true]
    by_cases fits : RsaSpec.os2ip S ^ bytesValue E % bytesValue M < 256 ^ size
    · rw [i2osp_some _ _ fits]
      dsimp only
      have dl : (RsaSpec.digits (RsaSpec.os2ip S ^ bytesValue E % bytesValue M) size).length = size := by
        rw [digits_eq, i2ospDigits_length]
      have doct : ∀ o ∈ RsaSpec.digits (RsaSpec.os2ip S ^ bytesValue E % bytesValue M) size, o < 256 := by
        rw [digits_eq]; exact i2ospDigits_octets _ _
      have := verifyEncodedPss_eq _ message (k.bits - 1) (by rw [dl]; omega) doct mo (by omega) (by
        rw [dl]; have := kf.long; have := kf.octets; omega)
      rw [dl] at this
      rw [← this]
      congr 1
      omega
    · unfold RsaSpec.i2osp; rw [if_pos (by omega)]
  · simp [lt]

end NetCrypto.RsaProof
