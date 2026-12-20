import NetCrypto.SoftwareArithmetic

namespace NetCrypto.Ed25519Scalar

def bitValue (bit : Bool) : Nat := if bit then 1 else 0

/-- Horner evaluation of a scalar's bits, most significant bit first. -/
def value (bits : List Bool) : Nat :=
  bits.foldl (fun acc bit => acc + acc + bitValue bit) 0

/-- One addition of canonical scalar residues, with an optional carry bit. -/
def add (order left right : Nat) (carry : Bool) : Nat :=
  let sum := left + right + bitValue carry
  if sum < order then sum else sum - order

theorem add_eq_mod (order left right : Nat) (carry : Bool)
    (leftBound : left < order) (rightBound : right < order) :
    add order left right carry = (left + right + bitValue carry) % order := by
  have bitBound : bitValue carry ≤ 1 := by cases carry <;> decide
  exact MachineBounds.scalarAddReduce order left right (bitValue carry)
    leftBound rightBound bitBound

def reduce (order : Nat) (bits : List Bool) : Nat :=
  bits.foldl (fun acc bit => add order acc acc bit) 0

/-- The scalar reduction schedule computes the canonical residue of the bit word. -/
theorem reduce_eq_mod (order : Nat) (positive : 0 < order) (bits : List Bool) :
    reduce order bits = value bits % order := by
  have foldWith (bits : List Bool) (acc : Nat) :
      bits.foldl (fun a bit => add order a a bit) (acc % order) =
        (bits.foldl (fun a bit => a + a + bitValue bit) acc) % order := by
    induction bits generalizing acc with
    | nil => rfl
    | cons bit rest ih =>
      have bounded := Nat.mod_lt acc positive
      simp only [List.foldl_cons]
      rw [add_eq_mod order _ _ bit bounded bounded]
      have normalized :
          (acc % order + acc % order + bitValue bit) % order =
            (acc + acc + bitValue bit) % order := by
        simp only [Nat.add_mod, Nat.mod_mod]
      rw [normalized, ih]
  simpa [reduce, value] using foldWith bits 0

def multiply (order factor : Nat) (bits : List Bool) : Nat :=
  bits.foldl (fun acc bit =>
    add order (add order acc acc false) (if bit then factor else 0) false) 0

/-- Doubling and adding a selected canonical factor computes a product modulo the order. -/
theorem multiply_eq_mod (order factor : Nat) (factorBound : factor < order)
    (bits : List Bool) : multiply order factor bits = (factor * value bits) % order := by
  have positive : 0 < order := by omega
  have foldWith (bits : List Bool) (acc : Nat) :
      bits.foldl (fun a bit => add order (add order a a false)
        (if bit then factor else 0) false) ((factor * acc) % order) =
        (factor * bits.foldl (fun a bit => a + a + bitValue bit) acc) % order := by
    induction bits generalizing acc with
    | nil => rfl
    | cons bit rest ih =>
      let residue := (factor * acc) % order
      have bounded : residue < order := Nat.mod_lt _ positive
      have doubled : add order residue residue false = (residue + residue) % order := by
        simpa [bitValue] using add_eq_mod order residue residue false bounded bounded
      have addendBound : (if bit then factor else 0) < order := by
        cases bit <;> simp_all
      have step :
          add order (add order residue residue false) (if bit then factor else 0) false =
            (factor * (acc + acc + bitValue bit)) % order := by
        rw [doubled, add_eq_mod order _ _ false (Nat.mod_lt _ positive) addendBound]
        have addend : (if bit then factor else 0) = factor * bitValue bit := by
          cases bit <;> simp [bitValue]
        rw [addend]
        simp only [bitValue, Bool.false_eq_true, ite_false, Nat.add_zero,
          Nat.mul_add, residue, Nat.add_mod, Nat.mod_mod]
      simp only [List.foldl_cons]
      rw [show (factor * acc) % order = residue from rfl, step, ih]
  simpa [multiply, value] using foldWith bits 0

/-- Scalar assembly for signing, given the nonce, challenge and secret bit words. -/
theorem signatureScalar_eq (order : Nat) (positive : 0 < order)
    (nonce challenge secret : List Bool) :
    add order (reduce order nonce) (multiply order (reduce order secret) challenge) false =
      (value nonce + value secret * value challenge) % order := by
  rw [reduce_eq_mod order positive nonce, reduce_eq_mod order positive secret]
  rw [multiply_eq_mod order _ (Nat.mod_lt _ positive)]
  rw [add_eq_mod order _ _ false (Nat.mod_lt _ positive) (Nat.mod_lt _ positive)]
  simp only [bitValue, Bool.false_eq_true, ite_false, Nat.add_zero]
  simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]

def littleValue : List Bool → Nat
  | [] => 0
  | bit :: rest => bitValue bit + 2 * littleValue rest

def pointStep (addPoint : Point → Point → Point) (state : Point × Point) (bit : Bool) :
    Point × Point :=
  let sum := addPoint state.1 state.2
  (if bit then sum else state.1, addPoint state.2 state.2)

/-- The low-to-high Ed25519 point loop represents the scalar in its result.
The hypothesis states the addition law for multiples of its fixed base point. -/
theorem pointFold_eq (addPoint : Point → Point → Point) (multiple : Nat → Point)
    (addCorrect : ∀ a b, addPoint (multiple a) (multiple b) = multiple (a + b))
    (bits : List Bool) (acc power : Nat) :
    (bits.foldl (pointStep addPoint) (multiple acc, multiple power)).1 =
      multiple (acc + power * littleValue bits) := by
  induction bits generalizing acc power with
  | nil => simp [littleValue]
  | cons bit rest ih =>
    cases bit <;> simp only [List.foldl_cons, pointStep, Bool.false_eq_true,
      ite_false, ite_true, addCorrect, littleValue, bitValue]
    · rw [ih]
      congr 1
      simp [Nat.mul_add, Nat.add_mul, Nat.two_mul]
    · rw [ih]
      congr 1
      simp [Nat.mul_add, Nat.add_mul, Nat.add_assoc, Nat.two_mul]

end NetCrypto.Ed25519Scalar
