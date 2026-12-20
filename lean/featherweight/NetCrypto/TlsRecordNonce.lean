import Lean

/-!
TLS 1.3 per-record nonces (RFC 8446 §5.3).
NetTlsRecord reads the low sequence octet and the last remaining IV
octet at each step. Prepending restores the suffix's network order.
-/
namespace NetCrypto.TlsRecordNonce

def octetBits : Nat := 8
def radix : Nat := 2 ^ octetBits
def sequenceOctets : Nat := 8
def nonceOctets : Nat := 12
def prefixOctets : Nat := nonceOctets - sequenceOctets
def sequenceCapacity : Nat := radix ^ sequenceOctets

/-- The IV and result here run from the least significant byte upward. -/
def mixSuffix : List Nat → Nat → List Nat
  | [], _ => []
  | octet :: remaining, sequence =>
      (octet ^^^ (sequence % radix)) :: mixSuffix remaining (sequence / radix)

def nonce (iv : List Nat) (sequence : Nat) : List Nat :=
  iv.take prefixOctets ++ (mixSuffix (iv.drop prefixOctets).reverse sequence).reverse

/-- Mask, shift, and prepend as in the Brava loop. -/
def prependSuffix : List Nat → Nat → List Nat → List Nat
  | [], _, accumulated => accumulated
  | octet :: remaining, sequence, accumulated =>
    prependSuffix remaining (sequence >>> octetBits)
      ((octet ^^^ (sequence &&& (radix - 1))) :: accumulated)

theorem prependSuffix_eq (iv : List Nat) (sequence : Nat) (accumulated : List Nat) :
    prependSuffix iv sequence accumulated = (mixSuffix iv sequence).reverse ++ accumulated := by
  induction iv generalizing sequence accumulated with
  | nil => rfl
  | cons octet tail ih =>
    simp only [prependSuffix, mixSuffix, ih, List.reverse_cons, List.append_assoc, List.singleton_append]
    simp only [radix, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]

theorem nonce_eq_prepend (iv : List Nat) (sequence : Nat) :
    nonce iv sequence = iv.take prefixOctets ++ prependSuffix (iv.drop prefixOctets).reverse sequence [] := by
  simp [nonce, prependSuffix_eq]

private theorem mixSuffix_length (iv : List Nat) (sequence : Nat) :
    (mixSuffix iv sequence).length = iv.length := by
  induction iv generalizing sequence with
  | nil => rfl
  | cons byte tail ih => simp [mixSuffix, ih]

theorem nonce_length (iv : List Nat) (sequence : Nat) (length : iv.length = nonceOctets) :
    (nonce iv sequence).length = nonceOctets := by
  simp [nonce, mixSuffix_length, length, prefixOctets, nonceOctets, sequenceOctets]

private theorem mixSuffix_zero (iv : List Nat) : mixSuffix iv 0 = iv := by
  induction iv with
  | nil => rfl
  | cons octet tail ih => simp [mixSuffix, ih]

theorem nonce_zero (iv : List Nat) : nonce iv 0 = iv := by
  simp [nonce, mixSuffix_zero]

private theorem mixSuffix_fits (iv : List Nat) (sequence : Nat)
    (bounded : ∀ octet ∈ iv, octet < radix) :
    ∀ octet ∈ mixSuffix iv sequence, octet < radix := by
  induction iv generalizing sequence with
  | nil => simp [mixSuffix]
  | cons head tail ih =>
    have first : (head ^^^ (sequence % radix)) < radix :=
      @Nat.xor_lt_two_pow head (sequence % radix) octetBits (bounded head (by simp))
        (Nat.mod_lt sequence (by decide : 0 < radix))
    have rest := ih (sequence / radix) (fun octet member => bounded octet (List.mem_cons_of_mem _ member))
    simpa only [mixSuffix, List.forall_mem_cons] using And.intro first rest

theorem nonce_octets_fit (iv : List Nat) (sequence : Nat)
    (bounded : ∀ octet ∈ iv, octet < radix) :
    ∀ octet ∈ nonce iv sequence, octet < radix := by
  intro octet member
  simp only [nonce, List.mem_append, List.mem_reverse] at member
  rcases member with inPrefix | inSuffix
  · exact bounded octet (List.mem_of_mem_take inPrefix)
  · exact mixSuffix_fits _ _ (fun b h => bounded b (List.mem_of_mem_drop (List.mem_reverse.mp h))) octet inSuffix

private theorem xor_cancel {iv a b : Nat} (eq : iv ^^^ a = iv ^^^ b) : a = b := by
  have h := congrArg (iv ^^^ ·) eq
  simpa only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] using h

private theorem mixSuffix_injective (iv : List Nat) (a b : Nat)
    (aFits : a < radix ^ iv.length) (bFits : b < radix ^ iv.length)
    (same : mixSuffix iv a = mixSuffix iv b) : a = b := by
  induction iv generalizing a b with
  | nil => simp at aFits bFits; omega
  | cons octet tail ih =>
    have equal := List.cons.inj same
    have low := xor_cancel equal.1
    have radixPos : 0 < radix := by decide
    have shrink (n : Nat) (fit : n < radix ^ (octet :: tail).length) :
        n / radix < radix ^ tail.length := by
      apply (Nat.div_lt_iff_lt_mul radixPos).2
      simpa only [List.length_cons, Nat.pow_succ] using fit
    have high := ih (a / radix) (b / radix) (shrink a aFits) (shrink b bFits) equal.2
    rw [← Nat.mod_add_div a radix, ← Nat.mod_add_div b radix, low, high]

/-- One static IV yields a distinct nonce for every distinct 64-bit sequence. -/
theorem nonce_injective (iv : List Nat) (length : iv.length = nonceOctets)
    (a b : Nat) (aFits : a < sequenceCapacity) (bFits : b < sequenceCapacity)
    (same : nonce iv a = nonce iv b) : a = b := by
  have suffixLength : (iv.drop prefixOctets).reverse.length = sequenceOctets := by
    simp [length, prefixOctets, nonceOctets, sequenceOctets]
  unfold nonce at same
  apply mixSuffix_injective (iv.drop prefixOctets).reverse a b
  · simpa only [suffixLength, sequenceCapacity] using aFits
  · simpa only [suffixLength, sequenceCapacity] using bFits
  · exact List.reverse_inj.mp (List.append_cancel_left same)

/-- The source reserves the largest word as the exhausted state. -/
def exhaustedSequence : Nat := sequenceCapacity - 1

def aesRecordLimit : Nat := 2 ^ 24

def usable (aes : Bool) (sequence : Nat) : Prop :=
  sequence < exhaustedSequence ∧ (aes = true → sequence < aesRecordLimit)

/-- Advancing a usable sequence never wraps and reaches at most the
    exclusive AES record bound in the AES-GCM case. -/
theorem advance_fits (aes : Bool) (sequence : Nat) (allowed : usable aes sequence) :
    sequence + 1 < sequenceCapacity ∧ (aes = true → sequence + 1 ≤ aesRecordLimit) := by
  obtain ⟨sequenceFits, aesFits⟩ := allowed
  exact ⟨by unfold exhaustedSequence at sequenceFits; omega, fun h => Nat.succ_le_of_lt (aesFits h)⟩

/-- Both suites leave one usable record at their KeyUpdate threshold,
    and the following counter value is exhausted for that suite. -/
theorem update_reservation (aes : Bool) :
    let limit := if aes then aesRecordLimit else exhaustedSequence
    usable aes (limit - 1) ∧ ¬ usable aes limit := by
  cases aes <;> unfold usable <;> decide

/-- Within a single key epoch, two different offsets in the successfully
    threaded sequence state yield different record nonces. -/
theorem threaded_nonces_distinct (iv : List Nat) (length : iv.length = nonceOctets)
    (first left right : Nat) (earlier : left < right)
    (rightFits : first + right < sequenceCapacity) :
    nonce iv (first + left) ≠ nonce iv (first + right) := by
  intro same
  have equality := nonce_injective iv length (first + left) (first + right)
    (by omega) rightFits same
  omega

/-- info: 'NetCrypto.TlsRecordNonce.nonce_eq_prepend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nonce_eq_prepend

/-- info: 'NetCrypto.TlsRecordNonce.update_reservation' does not depend on any axioms -/
#guard_msgs in
#print axioms update_reservation

/-- info: 'NetCrypto.TlsRecordNonce.nonce_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms nonce_injective

/-- info: 'NetCrypto.TlsRecordNonce.nonce_octets_fit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms nonce_octets_fit

/-- info: 'NetCrypto.TlsRecordNonce.nonce_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms nonce_zero

/-- info: 'NetCrypto.TlsRecordNonce.advance_fits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms advance_fits

/-- info: 'NetCrypto.TlsRecordNonce.threaded_nonces_distinct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms threaded_nonces_distinct

end NetCrypto.TlsRecordNonce
