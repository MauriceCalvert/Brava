import Lean

/-!
The X25519 loop in standard_source/NetX25519/net_x25519.brava stores
the two ladder points in the order determined by its last scalar bit.
The control proof treats the ladder step as an arbitrary function.
-/
namespace NetCrypto.X25519Ladder

def swapIf (flag : Bool) (pair : α × α) : α × α :=
  if flag then (pair.2, pair.1) else pair

/-- The machine-independent value of the multiply-and-XOR limb swap. -/
theorem xorLimbSwap (left right : Nat) (flag : Bool) :
    let difference := (left ^^^ right) * flag.toNat
    (left ^^^ difference, right ^^^ difference) = swapIf flag (left, right) := by
  cases flag
  · simp [swapIf, Bool.toNat]
  · change (left ^^^ (left ^^^ right) * 1, right ^^^ (left ^^^ right) * 1) = (right, left)
    simp only [Nat.mul_one]
    congr 1
    · rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    · rw [Nat.xor_comm left right, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

private theorem swapIf_twice (flag : Bool) (pair : α × α) :
    swapIf flag (swapIf flag pair) = pair := by
  cases flag <;> cases pair <;> rfl

private theorem swapIf_compose (next previous : Bool) (pair : α × α) :
    swapIf (next ^^ previous) (swapIf previous pair) = swapIf next pair := by
  cases next <;> cases previous <;> cases pair <;> rfl

/-- Reference ladder with the point order restored after each scalar bit. -/
def orderedRun (step : α × α → α × α) : List Bool → α × α → α × α
  | [], pair => pair
  | bit :: remaining, pair =>
    orderedRun step remaining (swapIf bit (step (swapIf bit pair)))

/-- Deferred swap schedule used by the Brava ladder, including its final swap. -/
def deferredRun (step : α × α → α × α) : List Bool → Bool → α × α → α × α
  | [], previous, pair => swapIf previous pair
  | bit :: remaining, previous, pair =>
    deferredRun step remaining bit (step (swapIf (bit ^^ previous) pair))

/-- The deferred swap schedule agrees with the ordered ladder for every bit sequence. -/
theorem deferredRun_eq_orderedRun (step : α × α → α × α) (bits : List Bool)
    (previous : Bool) (pair : α × α) :
    deferredRun step bits previous (swapIf previous pair) = orderedRun step bits pair := by
  induction bits generalizing previous pair with
  | nil => exact swapIf_twice previous pair
  | cons bit remaining ih =>
    simp only [deferredRun, orderedRun, swapIf_compose]
    rw [← ih bit (swapIf bit (step (swapIf bit pair))), swapIf_twice]

/-- The all-zero initial swap flag in Brava requires no initial point exchange. -/
theorem initialRun_eq_orderedRun (step : α × α → α × α) (bits : List Bool) (pair : α × α) :
    deferredRun step bits false pair = orderedRun step bits pair :=
  deferredRun_eq_orderedRun step bits false pair

private def clampLow (octet : Nat) : Nat := octet &&& 0xF8

private def clampHigh (octet : Nat) : Nat := (octet &&& 0x7F) ||| 0x40

set_option maxRecDepth 4096 in
/-- Low three bits clear, high byte bit 7 clear, and high byte bit 6 set. -/
theorem clampBoundaryBytes : ∀ octet : Fin 256,
    clampLow octet.val < 256 ∧ clampLow octet.val % 8 = 0 ∧
      64 ≤ clampHigh octet.val ∧ clampHigh octet.val < 128 := by decide

/-- The octet OR reduction used by agreement detects exactly the all-zero output. -/
theorem allZeroCheck (octets : List Nat) :
    octets.foldl (· ||| ·) 0 = 0 ↔ ∀ octet ∈ octets, octet = 0 := by
  have go (xs : List Nat) (acc : Nat) :
      xs.foldl (· ||| ·) acc = 0 ↔ acc = 0 ∧ (∀ x ∈ xs, x = 0) := by
    induction xs generalizing acc with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons, ih, Nat.or_eq_zero_iff, List.mem_cons, forall_eq_or_imp]
      exact and_assoc
  simpa using go octets 0

/-- info: 'NetCrypto.X25519Ladder.xorLimbSwap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms xorLimbSwap

/-- info: 'NetCrypto.X25519Ladder.initialRun_eq_orderedRun' does not depend on any axioms -/
#guard_msgs in
#print axioms initialRun_eq_orderedRun

/-- info: 'NetCrypto.X25519Ladder.clampBoundaryBytes' depends on axioms: [propext] -/
#guard_msgs in
#print axioms clampBoundaryBytes

/-- info: 'NetCrypto.X25519Ladder.allZeroCheck' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms allZeroCheck


end NetCrypto.X25519Ladder
