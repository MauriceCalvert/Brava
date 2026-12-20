/-!
ITU-T X.690 (02/2021), Distinguished Encoding Rules, for the values the TLS
stack reads: a SEQUENCE of two INTEGERs (RFC 8017 `RSAPublicKey`, RFC 5480
`ECDSA-Sig-Value`). Written from the standard alone; nothing here refers to
`standard_source/NetDer`.

* 8.1.1: an encoding is identifier octets, length octets, contents octets.
* 8.1.2.2: identifier octet, low tag number form (tag number at most 30):
  bits 8-7 the class, bit 6 primitive (0) / constructed (1), bits 5-1 the
  tag number. X.680 8.6: UNIVERSAL 2 is INTEGER, UNIVERSAL 16 SEQUENCE.
* 8.1.3.3-8.1.3.5 (definite form): short form, one octet, bit 8 zero, the
  length (at most 127) in bits 7-1; long form, an initial octet with bit 8
  one and the number `k` of subsequent octets in bits 7-1 (`1 ≤ k ≤ 126`;
  0 is the indefinite form, 127 is reserved), then the length as an
  unsigned big-endian base-256 number in the `k` octets.
* 10.1 (DER): the definite form, in the minimum number of octets.
* 8.3: INTEGER is primitive (8.3.1), its contents one or more octets
  (8.3.1), a two's complement binary number (8.3.3), the first nine bits
  never all ones nor all zeros (8.3.2).
* 8.9.2 / 10.2: SEQUENCE is constructed; its contents are the complete
  encodings of the component values in order (no DEFAULT components here).

`derLength` and `intContents` are the constructive encodings; the theorems at
the end show that they are the encodings the standard's rules describe
(`derLength_definite`, `derLength_minimal`, `intContents_valid`,
`intContents_unique`).
-/
namespace NetCrypto.DerSpec

/-- The value of big-endian base-256 octets (8.1.3.5 c, 8.3.3). -/
def octetsValue (os : List Nat) : Nat := os.foldl (fun v o => v * 256 + o) 0

/-- The big-endian base-256 digits of `n` without leading zero digit (empty
for 0). -/
def natOctets (n : Nat) : List Nat :=
  if h : n = 0 then [] else natOctets (n / 256) ++ [n % 256]
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

/-- 8.1.2.2: the identifier octet of class `cls` (0 universal), form and tag
number `number ≤ 30`. -/
def identifierOctet (cls : Nat) (constructed : Bool) (number : Nat) : Nat :=
  cls * 64 + (if constructed then 32 else 0) + number

/-- X.680 8.6 Table 1. -/
def INTEGER_TAG : Nat := 2
def SEQUENCE_TAG : Nat := 16

/-- 8.1.3.3-8.1.3.5: `os` is a definite-form length encoding of `L`. -/
def DefiniteLength (L : Nat) (os : List Nat) : Prop :=
  (L ≤ 127 ∧ os = [L]) ∨
  ∃ ds : List Nat, 1 ≤ ds.length ∧ ds.length ≤ 126 ∧ (∀ d ∈ ds, d < 256) ∧ octetsValue ds = L ∧
    os = (128 + ds.length) :: ds

/-- 10.1: the DER length octets of `L` (short form when it fits, else the
long form with the fewest subsequent octets). -/
def derLength (L : Nat) : List Nat :=
  if L < 128 then [L] else (128 + (natOctets L).length) :: natOctets L

/-- 8.1.1: identifier, length and contents octets. -/
def tlv (identifier : Nat) (contents : List Nat) : List Nat :=
  identifier :: derLength contents.length ++ contents

/-- 8.3.3: the two's complement value of contents octets. -/
def twosComplement (os : List Nat) : Int :=
  match os with
  | [] => 0
  | o :: _ => if 128 ≤ o then (octetsValue os : Int) - (256 : Int) ^ os.length else octetsValue os

/-- 8.3.1-8.3.3: `os` are valid INTEGER contents octets of `v`. -/
def IntegerContents (v : Int) (os : List Nat) : Prop :=
  os ≠ [] ∧ (∀ o ∈ os, o < 256) ∧
  (∀ a b rest, os = a :: b :: rest → ¬ (a = 255 ∧ 128 ≤ b) ∧ ¬ (a = 0 ∧ b < 128)) ∧
  twosComplement os = v

/-- The INTEGER contents of a nonnegative `a`: its digits, with a leading
zero octet when the first digit has bit 8 set (so the sign bit is 0). -/
def intContents (a : Nat) : List Nat :=
  match natOctets a with
  | [] => [0]
  | o :: os => if 128 ≤ o then 0 :: o :: os else o :: os

/-- The DER encoding of SEQUENCE { INTEGER a, INTEGER b } for `a, b ≥ 0`. -/
def seqOfTwoIntegers (a b : Nat) : List Nat :=
  tlv (identifierOctet 0 true SEQUENCE_TAG)
    (tlv (identifierOctet 0 false INTEGER_TAG) (intContents a) ++
      tlv (identifierOctet 0 false INTEGER_TAG) (intContents b))

/-- The minimal big-endian unsigned octets of `a`: its digits, one zero
octet for 0. -/
def minimalOctets (a : Nat) : List Nat := if a = 0 then [0] else natOctets a

/-! ### The constructive encodings are the standard's -/

theorem natOctets_zero : natOctets 0 = [] := by rw [natOctets]; rfl

theorem natOctets_pos (n : Nat) (h : 0 < n) : natOctets n = natOctets (n / 256) ++ [n % 256] := by
  rw [natOctets, dif_neg (by omega)]

theorem octetsValue_append (l : List Nat) (x : Nat) : octetsValue (l ++ [x]) = octetsValue l * 256 + x := by
  simp [octetsValue, List.foldl_append]

theorem octetsValue_natOctets (n : Nat) : octetsValue (natOctets n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n = 0
    · subst h; rw [natOctets_zero]; rfl
    · rw [natOctets_pos n (by omega), octetsValue_append, ih _ (Nat.div_lt_self (by omega) (by decide))]
      omega

theorem natOctets_octets (n : Nat) : ∀ o ∈ natOctets n, o < 256 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n = 0
    · subst h; simp [natOctets_zero]
    · rw [natOctets_pos n (by omega)]
      intro o ho
      simp only [List.mem_append, List.mem_singleton] at ho
      rcases ho with ho | ho
      · exact ih _ (Nat.div_lt_self (by omega) (by decide)) o ho
      · omega

theorem natOctets_ne_nil (n : Nat) (h : 0 < n) : natOctets n ≠ [] := by
  rw [natOctets_pos n h]; simp

theorem natOctets_head (n : Nat) (h : 0 < n) : (natOctets n).head? ≠ some 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [natOctets_pos n h]
    by_cases hq : n / 256 = 0
    · rw [hq, natOctets_zero]; simp; omega
    · have ne := natOctets_ne_nil (n / 256) (by omega)
      have ih' := ih (n / 256) (Nat.div_lt_self h (by decide : 1 < 256)) (by omega)
      cases hc : natOctets (n / 256) with
      | nil => exact absurd hc ne
      | cons c cs => rw [hc] at ih'; simpa using ih'

theorem natOctets_length_le (k n : Nat) (h : n < 256 ^ k) : (natOctets n).length ≤ k := by
  induction k generalizing n with
  | zero => simp at h; subst h; simp [natOctets_zero]
  | succ k ih =>
    by_cases hn : n = 0
    · subst hn; simp [natOctets_zero]
    · rw [natOctets_pos n (by omega)]
      have : n / 256 < 256 ^ k := by
        rw [Nat.pow_succ] at h; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h)
      simp only [List.length_append, List.length_singleton]
      have := ih _ this; omega

/-- Induction from the end of a list. -/
theorem revInd {motive : List Nat → Prop} (nil : motive []) (snoc : ∀ l x, motive l → motive (l ++ [x]))
    (l : List Nat) : motive l := by
  rw [← List.reverse_reverse l]
  induction l.reverse with
  | nil => exact nil
  | cons x t ih => rw [List.reverse_cons]; exact snoc _ _ ih

theorem octetsValue_lt (l : List Nat) (h : ∀ o ∈ l, o < 256) : octetsValue l < 256 ^ l.length := by
  induction l using revInd with
  | nil => simp [octetsValue]
  | snoc l x ih =>
    rw [octetsValue_append]
    have hl := ih (fun o ho => h o (by simp [ho]))
    have hx := h x (by simp)
    simp only [List.length_append, List.length_singleton, Nat.pow_succ]
    have h1 : octetsValue l * 256 + x < (octetsValue l + 1) * 256 := by omega
    exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ hl)

theorem octetsValue_ge_head (h : Nat) (t : List Nat) : h * 256 ^ t.length ≤ octetsValue (h :: t) := by
  induction t using revInd with
  | nil => simp [octetsValue]
  | snoc t x ih =>
    rw [← List.cons_append, octetsValue_append]
    simp only [List.length_append, List.length_singleton, Nat.pow_succ, ← Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_right 256 ih) (Nat.le_add_right _ _)

theorem natOctets_octetsValue (l : List Nat) (h : ∀ o ∈ l, o < 256) (hd : l.head? ≠ some 0) :
    natOctets (octetsValue l) = l := by
  induction l using revInd with
  | nil => simp [octetsValue, natOctets_zero]
  | snoc l x ih =>
    have hx := h x (by simp)
    rw [octetsValue_append]
    cases l with
    | nil =>
      simp at hd
      simp only [octetsValue, List.foldl_nil, Nat.zero_mul, Nat.zero_add, List.nil_append]
      rw [natOctets_pos x (by omega), Nat.div_eq_of_lt hx, Nat.mod_eq_of_lt hx, natOctets_zero]; rfl
    | cons a t =>
      have ha : a ≠ 0 := by simpa using hd
      have ho : ∀ o ∈ a :: t, o < 256 := fun o ho => h o (List.mem_append_left _ ho)
      have hpos : 0 < octetsValue (a :: t) := by
        have := octetsValue_ge_head a t
        have : 0 < a * 256 ^ t.length := Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
        omega
      rw [natOctets_pos _ (by omega)]
      have e1 : (octetsValue (a :: t) * 256 + x) / 256 = octetsValue (a :: t) := by omega
      have e2 : (octetsValue (a :: t) * 256 + x) % 256 = x := by omega
      rw [e1, e2, ih ho (by simpa using ha)]

/-- `derLength` is a definite-form length encoding (for any length with at
most 126 length octets). -/
theorem derLength_definite (L : Nat) (h : L < 256 ^ 126) : DefiniteLength L (derLength L) := by
  unfold derLength DefiniteLength
  by_cases hs : L < 128
  · rw [if_pos hs]; left; exact ⟨by omega, rfl⟩
  · rw [if_neg hs]; right
    refine ⟨natOctets L, ?_, natOctets_length_le 126 L h, natOctets_octets L, octetsValue_natOctets L, rfl⟩
    have := natOctets_ne_nil L (by omega)
    cases hn : natOctets L with
    | nil => exact absurd hn this
    | cons _ _ => simp

/-- 10.1: no definite-form encoding of `L` is shorter than `derLength L`. -/
theorem derLength_minimal (L : Nat) (os : List Nat) (h : DefiniteLength L os) :
    (derLength L).length ≤ os.length := by
  unfold derLength
  rcases h with ⟨_, rfl⟩ | ⟨ds, h1, _, hd, hv, rfl⟩
  · split
    · simp
    · omega
  · split
    · simp
    · simp only [List.length_cons, Nat.add_le_add_iff_right]
      rw [← hv]; exact natOctets_length_le _ _ (octetsValue_lt ds hd)

theorem octetsValue_cons_zero (t : List Nat) : octetsValue (0 :: t) = octetsValue t := by
  simp [octetsValue]

/-- `intContents a` are INTEGER contents octets of `a` (8.3.1-8.3.3). -/
theorem intContents_valid (a : Nat) : IntegerContents a (intContents a) := by
  unfold IntegerContents
  have hoct := natOctets_octets a
  have hval := octetsValue_natOctets a
  by_cases ha : a = 0
  · subst ha
    rw [show intContents 0 = [0] by unfold intContents; rw [natOctets_zero]]
    refine ⟨by simp, by simp, by simp, by simp [twosComplement, octetsValue]⟩
  have hhd := natOctets_head a (by omega)
  have hlt := octetsValue_lt _ hoct
  cases hn : natOctets a with
  | nil => exact absurd hn (natOctets_ne_nil a (by omega))
  | cons o os =>
    rw [show intContents a = (if 128 ≤ o then 0 :: o :: os else o :: os) by unfold intContents; rw [hn]]
    rw [hn] at hoct hval hhd hlt
    have ho0 : o ≠ 0 := by simpa using hhd
    have ho : o < 256 := hoct o (by simp)
    by_cases hb : 128 ≤ o
    · simp only [hb, if_true]
      refine ⟨by simp, ?_, ?_, ?_⟩
      · intro x hx; simp at hx; rcases hx with rfl | hx; · decide
        exact hoct x (by simp [hx])
      · intro x y r he; simp at he; omega
      · simp [twosComplement, octetsValue_cons_zero, hval]
    · simp only [hb, if_false]
      refine ⟨by simp, hoct, ?_, ?_⟩
      · intro x y r he; simp at he; omega
      · simp [twosComplement, hb, hval]

/-- The INTEGER contents of a nonnegative value are unique: 8.3.2 leaves
exactly one encoding, `intContents a`. -/
theorem intContents_unique (a : Nat) (os : List Nat) (h : IntegerContents a os) : os = intContents a := by
  obtain ⟨hne, hoct, hmin, hval⟩ := h
  cases os with
  | nil => exact absurd rfl hne
  | cons o rest =>
    have hlt := octetsValue_lt _ hoct
    have ho : o < 128 := by
      by_cases hb : 128 ≤ o
      · simp only [twosComplement, if_pos hb] at hval
        have h1 : (octetsValue (o :: rest) : Int) < (256 : Int) ^ (o :: rest).length := by
          have := Int.ofNat_lt.mpr hlt
          rw [Int.natCast_pow] at this
          exact this
        omega
      · omega
    simp only [twosComplement, if_neg (show ¬ 128 ≤ o by omega)] at hval
    have hv : octetsValue (o :: rest) = a := by exact_mod_cast hval
    unfold intContents
    cases rest with
    | nil =>
      have : a = o := by rw [← hv]; simp [octetsValue]
      subst this
      by_cases h0 : a = 0
      · subst h0; rw [natOctets_zero]
      · rw [natOctets_pos a (by omega), Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), natOctets_zero]
        simp; omega
    | cons b r =>
      have hb := hoct b (by simp)
      by_cases h0 : o = 0
      · subst h0
        have hb2 : 128 ≤ b := by have := (hmin 0 b r rfl).2; omega
        have ht : natOctets a = b :: r := by
          rw [← hv, octetsValue_cons_zero]
          exact natOctets_octetsValue _ (fun x hx => hoct x (List.mem_cons_of_mem _ hx)) (by simp; omega)
        rw [ht]; simp [hb2]
      · have ht : natOctets a = o :: b :: r := by
          rw [← hv]; exact natOctets_octetsValue _ hoct (by simp; omega)
        rw [ht]; simp only [show ¬ 128 ≤ o by omega, if_false]

end NetCrypto.DerSpec
