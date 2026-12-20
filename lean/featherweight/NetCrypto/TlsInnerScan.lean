import Lean

/-!
Value model for selecting the final nonzero octet in authenticated
TLSInnerPlaintext. It models the scan in NetTlsRecord.decode_inner.
-/
namespace NetCrypto.TlsInnerScan

def octetRadix : Nat := 256

def octetBits : Nat := 8

def packed (position : Nat) (octet : Fin octetRadix) : Nat :=
  (position <<< octetBits) + octet.val

def nonzero (octet : Fin octetRadix) : Nat :=
  (octet.val + octetRadix - 1) >>> octetBits

set_option maxRecDepth 4096 in
private theorem nonzero_value : ∀ octet : Fin octetRadix,
    nonzero octet = if octet.val = 0 then 0 else 1 := by decide

def scanStep (selected : Nat) (entry : Nat × Fin octetRadix) : Nat :=
  selected ^^^ ((selected ^^^ packed entry.1 entry.2) * nonzero entry.2)

def referenceStep (selected : Nat) (entry : Nat × Fin octetRadix) : Nat :=
  if entry.2.val = 0 then selected else packed entry.1 entry.2

private theorem scanStep_eq (selected : Nat) (entry : Nat × Fin octetRadix) :
    scanStep selected entry = referenceStep selected entry := by
  unfold scanStep referenceStep
  rw [nonzero_value]
  by_cases zero : entry.2.val = 0
  · simp [zero]
  · simp only [zero, ite_false, Nat.mul_one]
    rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

/-- The masked scan returns exactly the previous selection or the latest
    nonzero entry, with zero as the initial sentinel. -/
theorem scan_eq (entries : List (Nat × Fin octetRadix)) (initial : Nat) :
    entries.foldl scanStep initial = entries.foldl referenceStep initial := by
  induction entries generalizing initial with
  | nil => rfl
  | cons head tail ih => rw [List.foldl_cons, List.foldl_cons, scanStep_eq, ih]

theorem unpack_position (position : Nat) (octet : Fin octetRadix) :
    packed position octet >>> octetBits = position := by
  rw [packed, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  change (position * octetRadix + octet.val) / octetRadix = position
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by decide : 0 < octetRadix),
    Nat.div_eq_of_lt octet.isLt, Nat.zero_add]

theorem unpack_octet (position : Nat) (octet : Fin octetRadix) :
    packed position octet &&& (octetRadix - 1) = octet.val := by
  rw [packed, Nat.shiftLeft_eq]
  change (position * 2 ^ octetBits + octet.val) &&& (2 ^ octetBits - 1) = octet.val
  rw [Nat.and_two_pow_sub_one_eq_mod]
  change (position * octetRadix + octet.val) % octetRadix = octet.val
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt octet.isLt]

/-- info: 'NetCrypto.TlsInnerScan.scan_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms scan_eq

/-- info: 'NetCrypto.TlsInnerScan.unpack_position' depends on axioms: [propext] -/
#guard_msgs in
#print axioms unpack_position

/-- info: 'NetCrypto.TlsInnerScan.unpack_octet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms unpack_octet


end NetCrypto.TlsInnerScan
