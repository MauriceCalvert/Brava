import NetCrypto.Field25519Impl
import NetCrypto.Ed25519Spec
import NetCrypto.Sha512Impl
import NetCrypto.Ed25519Certificates

/-!
# Brava Ed25519 verification (`standard_source/NetEd25519`), the model

Each definition transcribes one Brava function of `net_ed25519.brava`
(or one loop body of it); `tools/check_ed25519.py` proves each equal to
the translation of the source text (`Ed25519Source.lean`). A field value
is its list of limbs (`Field25519Impl`), an `EdwardsPoint` the four lists.

Main theorems:

* `decodePoint_eq`: `decode_point` is RFC 8032 `point_decompress`;
* `addPoints_eq`, `multiplyPoint_eq`, `cofactor_eq`, `pointMatches_eq`:
  `add_points` is `point_add`, `multiply_point` is `point_mul` of the
  little-endian scalar, `cofactor` is `[8]`, `point_matches` is
  `point_equal`;
* `canonicalScalar_eq`: `canonical_scalar` is `S < L`;
* `verifyEd25519_eq`: `verify_ed25519` is `verifyStrict`, the §5.1.7
  check with the Brava order `[k]([8]A)`, the rejection of small-order
  `A` and `R`, and the message bound;
* `decompress_onCurve`: decoded points lie on the curve.

`Ed25519Group` proves the group-law facts and the comparison with RFC 8032
(`verifyEd25519_rfc`).
-/
namespace NetCrypto.Ed25519Impl
open NetCrypto.Field25519Impl

/-! ### The Brava functions -/

/-- `MAX_LENGTH`. -/
def maxLength : Nat := 2 ^ 32

/-- `BASEPOINT`, the encoded base point. -/
def basepoint : List Nat := [0x58, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66,
  0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66,
  0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66]

/-- `CURVE_D`, the encoded `d`. -/
def curveD : List Nat := [0xa3, 0x78, 0x59, 0x13, 0xca, 0x4d, 0xeb, 0x75, 0xab, 0xd8, 0x41, 0x41,
  0x4d, 0x0a, 0x70, 0x00, 0x98, 0xe8, 0x79, 0x77, 0x79, 0x40, 0xc7, 0x8c,
  0x73, 0xfe, 0x6f, 0x2b, 0xee, 0x6c, 0x03, 0x52]

/-- `SQRT_MINUS_ONE`, the encoded `sqrt(-1)`. -/
def sqrtMinusOne : List Nat := [0xb0, 0xa0, 0x0e, 0x4a, 0x27, 0x1b, 0xee, 0xc4, 0x78, 0xe4, 0x2f, 0xad,
  0x06, 0x18, 0x43, 0x2f, 0xa7, 0xd7, 0xfb, 0x3d, 0x99, 0x00, 0x4d, 0x2b,
  0x0b, 0xdf, 0xc1, 0x4f, 0x80, 0x24, 0x83, 0x2b]

/-- `ORDER`, the encoded group order `L`. -/
def order : List Nat := [0xed, 0xd3, 0xf5, 0x5c, 0x1a, 0x63, 0x12, 0x58, 0xd6, 0x9c, 0xf7, 0xa2,
  0xde, 0xf9, 0xde, 0x14, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x10]

/-- `EdwardsPoint`. -/
structure EdPoint where
  x : List Nat
  y : List Nat
  z : List Nat
  t : List Nat
deriving Inhabited

/-- One step of `canonical_scalar`'s loop; `some r` once it has returned `r`. -/
def scanStep (bytes : List Nat) (st : Option Bool) (i : Nat) : Option Bool :=
  match st with
  | some r => some r
  | none =>
    let offset := 32 - i
    if bytes.getD (offset - 1) 0 ≠ order.getD (offset - 1) 0 then
      some (decide (bytes.getD (offset - 1) 0 < order.getD (offset - 1) 0))
    else none

/-- `canonical_scalar`. -/
def canonicalScalar (bytes : List Nat) : Bool :=
  if bytes.length ≠ 32 then false else ((List.range' 0 32).foldl (scanStep bytes) none).getD false

/-- `field_matches`. -/
def fieldMatches (left right : List Nat) : Bool := (encodeField left = encodeField right : Bool)

/-- `sqrt_candidate`. -/
def sqrtCandidate (square : List Nat) : List Nat :=
  fieldSquare ((List.range' 2 250).foldl (fun result _ => fieldMultiply (fieldSquare result) square) square)

/-- The end of `decode_point` once `candidate` squares to `x^2`: the sign
tests and the point. -/
def decodeFinish (sign : Nat) (y one zero candidate : List Nat) : Option EdPoint :=
  if sign = 1 ∧ fieldMatches candidate zero then none else
  let candidateBytes := encodeField candidate
  if candidateBytes.length ≠ 32 then none else
  let candidate := if (candidateBytes.getD (1 - 1) 0 &&& 1) ≠ sign then fieldSubtract zero candidate
    else candidate
  some ⟨candidate, y, one, fieldMultiply candidate y⟩

/-- The part of `decode_point` after the ordinate test: `x^2`, its square
root and the sign. -/
def decodeTail (sign : Nat) (y parameter rootMinusOne : List Nat) : Option EdPoint :=
  let one := fieldConstant 1
  let zero := fieldConstant 0
  let yy := fieldSquare y
  let numerator := fieldSubtract yy one
  let denominator := fieldAdd (fieldMultiply parameter yy) one
  let square := fieldMultiply numerator (fieldInverse denominator)
  let candidate := sqrtCandidate square
  if !fieldMatches (fieldSquare candidate) square then
    let candidate := fieldMultiply candidate rootMinusOne
    if !fieldMatches (fieldSquare candidate) square then none else decodeFinish sign y one zero candidate
  else decodeFinish sign y one zero candidate

/-- `decode_point`. -/
def decodePoint (bytes parameter rootMinusOne : List Nat) : Option EdPoint :=
  if bytes.length ≠ 32 then none else
  let last := bytes.getD (32 - 1) 0
  let sign := last >>> 7
  let ordinate := bytes.take (32 - 1) ++ [last &&& 127]
  let ordinateValue := decodeField ordinate
  if (!ordinateValue.isSome) ∨ encodeField (ordinateValue.getD default) ≠ ordinate then none else
  decodeTail sign (ordinateValue.getD default) parameter rootMinusOne

/-- `identity`. -/
def identity : EdPoint := ⟨fieldConstant 0, fieldConstant 1, fieldConstant 1, fieldConstant 0⟩

/-- `add_points`. -/
def addPoints (left right : EdPoint) (twiceD : List Nat) : EdPoint :=
  let minus := fieldMultiply (fieldSubtract left.y left.x) (fieldSubtract right.y right.x)
  let plus := fieldMultiply (fieldAdd left.y left.x) (fieldAdd right.y right.x)
  let xyProduct := fieldMultiply twiceD (fieldMultiply left.t right.t)
  let depth := fieldMultiply left.z right.z
  let doubled := fieldAdd depth depth
  let difference := fieldSubtract plus minus
  let near := fieldSubtract doubled xyProduct
  let far := fieldAdd doubled xyProduct
  let sum := fieldAdd plus minus
  ⟨fieldMultiply difference near, fieldMultiply far sum, fieldMultiply near far, fieldMultiply difference sum⟩

/-- One step of the inner loop of `multiply_point`: `(result, multiple, bits)`. -/
def mulBit (twiceD : List Nat) (st : EdPoint × EdPoint × Nat) (_ : Nat) : EdPoint × EdPoint × Nat :=
  let result := if (st.2.2 &&& 1) = 1 then addPoints st.1 st.2.1 twiceD else st.1
  (result, addPoints st.2.1 st.2.1 twiceD, st.2.2 >>> 1)

/-- One step of the outer loop of `multiply_point`: `(result, multiple)`. -/
def mulOctet (twiceD : List Nat) (st : EdPoint × EdPoint) (octet : Nat) : EdPoint × EdPoint :=
  let r := (List.range' 1 8).foldl (mulBit twiceD) (st.1, st.2, octet)
  (r.1, r.2.1)

/-- `multiply_point`. -/
def multiplyPoint (base : EdPoint) (scalar : List Nat) (twiceD : List Nat) : EdPoint :=
  (scalar.foldl (mulOctet twiceD) (identity, base)).1

/-- `cofactor`. -/
def cofactor (point : EdPoint) (twiceD : List Nat) : EdPoint :=
  (List.range' 1 3).foldl (fun result _ => addPoints result result twiceD) point

/-- `point_matches`. -/
def pointMatches (left right : EdPoint) : Bool :=
  fieldMatches (fieldMultiply left.x right.z) (fieldMultiply right.x left.z) ∧
    fieldMatches (fieldMultiply left.y right.z) (fieldMultiply right.y left.z)

/-- `verify_ed25519`. -/
def verifyEd25519 (publicKey message signature : List Nat) : Bool :=
  if (publicKey.length ≠ 32 ∨ signature.length ≠ 64) ∨ message.length > maxLength - 64 then false else
  let scalar := signature.drop (signature.length - 32)
  if !canonicalScalar scalar then false else
  let parameter := decodeField curveD
  let root := decodeField sqrtMinusOne
  if (!parameter.isSome) ∨ (!root.isSome) then false else
  let parameter := parameter.getD default
  let root := root.getD default
  let encodedR := signature.take 32
  let base := decodePoint basepoint parameter root
  let signer := decodePoint publicKey parameter root
  let nonce := decodePoint encodedR parameter root
  if ((!base.isSome) ∨ (!signer.isSome)) ∨ (!nonce.isSome) then false else
  let base := base.getD default
  let signer := signer.getD default
  let nonce := nonce.getD default
  let twiceD := fieldAdd parameter parameter
  let strongSigner := cofactor signer twiceD
  let strongNonce := cofactor nonce twiceD
  if pointMatches strongSigner identity ∨ pointMatches strongNonce identity then false else
  let challenge := Sha512Impl.sha512Bytes ((encodedR ++ publicKey) ++ message)
  let left := cofactor (multiplyPoint base scalar twiceD) twiceD
  let right := addPoints strongNonce (multiplyPoint strongSigner challenge twiceD) twiceD
  pointMatches left right

/-- `ed25519_public_key_valid`: the key checks of `verify_ed25519`. -/
def publicKeyValid (publicKey : List Nat) : Bool :=
  let parameter := decodeField curveD
  let root := decodeField sqrtMinusOne
  if (!parameter.isSome) ∨ (!root.isSome) then false else
  let parameter := parameter.getD default
  let root := root.getD default
  let signer := decodePoint publicKey parameter root
  if (!signer.isSome) then false else
  let signer := signer.getD default
  let twiceD := fieldAdd parameter parameter
  !pointMatches (cofactor signer twiceD) identity

/-! ### Field values as elements of `GF(p)` -/

/-- `GF(p)` of the specification. -/
abbrev SF := Ed25519Spec.F

theorem p_eq : Ed25519Spec.p = Field25519.prime := rfl

/-- The element of `GF(p)` a list of limbs stands for. -/
def toS (v : List Nat) : SF := ⟨fv v % Field25519.prime, Nat.mod_lt _ (by decide)⟩

theorem toS_val (v : List Nat) : (toS v).val = fv v % Field25519.prime := rfl

theorem toS_add (a b : List Nat) : toS (fieldAdd a b) = toS a + toS b :=
  Fin.ext (congrArg Fin.val (toF_add a b))

theorem toS_sub (a b : List Nat) : toS (fieldSubtract a b) = toS a - toS b :=
  Fin.ext (congrArg Fin.val (toF_sub a b))

theorem toS_mul (a b : List Nat) : toS (fieldMultiply a b) = toS a * toS b :=
  Fin.ext (congrArg Fin.val (toF_mul a b))

theorem toS_square (a : List Nat) : toS (fieldSquare a) = toS a * toS a := toS_mul a a

theorem toS_zero : toS (fieldConstant 0) = 0 := by
  apply Fin.ext; rw [toS_val, fv_fieldConstant (by decide)]; rfl

theorem toS_one : toS (fieldConstant 1) = 1 := by
  apply Fin.ext; rw [toS_val, fv_fieldConstant (by decide)]; rfl

theorem toS_invStep (v r : List Nat) (s : Nat) (hs : s < 255) :
    toS (invStep v r s) = if inverseBit s then toS r * toS r * toS v else toS r * toS r := by
  have hc := inverse_condition s hs
  unfold invStep
  simp only
  by_cases c : (255 - 1 - s ≥ 8) ∨ ((235 >>> (255 - 1 - s)) &&& 1 = 1)
  · rw [if_pos c, toS_mul, toS_square, ← hc, if_pos (decide_eq_true c)]
  · rw [if_neg c, toS_square, ← hc, if_neg (by rw [decide_eq_true_eq]; exact c)]

/-- `field_inverse` is RFC 8032 `modp_inv`. -/
theorem toS_fieldInverse (v : List Nat) : toS (fieldInverse v) = Ed25519Spec.inv (toS v) := by
  unfold Ed25519Spec.inv
  rw [Ed25519Spec.fpow_eq, show Ed25519Spec.p - 2 = Field25519.prime - 2 from rfl,
    ← Field25519Power.inversePower, Field25519Power.powerAfter, inverseBits_eq, List.foldl_map, ← toS_one]
  unfold fieldInverse
  have key : ∀ (steps : List Nat) (r : List Nat), (∀ s ∈ steps, s < 255) →
      toS (steps.foldl (invStep v) r) = steps.foldl (fun result step =>
        if inverseBit step then result * result * toS v else result * result) (toS r) := by
    intro steps
    induction steps with
    | nil => intro r _; rfl
    | cons s ss ih =>
      intro r hs
      rw [List.foldl_cons, List.foldl_cons, ih _ (fun x hx => hs x (List.mem_cons_of_mem _ hx)),
        toS_invStep v r s (hs s (by simp))]
  exact key _ _ (fun s hs => by simp at hs; omega)

/-- `field_matches` compares the elements of `GF(p)`. -/
theorem fieldMatches_eq (a b : List Nat) : fieldMatches a b = decide (toS a = toS b) := by
  unfold fieldMatches
  rw [encodeField_eq, encodeField_eq]
  have pa := Nat.mod_lt (fv a) (show 0 < Field25519.prime by decide)
  have pb := Nat.mod_lt (fv b) (show 0 < Field25519.prime by decide)
  have big : Field25519.prime < 256 ^ 32 := by decide
  apply decide_eq_decide.mpr
  rw [octets_eq_iff _ _ _ (by omega) (by omega), Fin.ext_iff, toS_val, toS_val]

theorem sqrt_loop (x : List Nat) : ∀ n,
    toS ((List.range' 2 n).foldl (fun result _ => fieldMultiply (fieldSquare result) x) x) =
      toS x ^ (2 ^ (n + 1) - 1) := by
  intro n
  rw [List.range'_eq_map_range, List.foldl_map]
  induction n with
  | zero => simp only [List.range_zero, List.foldl_nil]; rw [Lean.Grind.Semiring.pow_one]
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, toS_mul, toS_square, ih,
      ← Lean.Grind.Semiring.pow_add, ← Lean.Grind.Semiring.pow_succ]
    congr 1
    have : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
    rw [Nat.pow_succ 2 (n + 1)]; omega

/-- `sqrt_candidate` is `x ^ ((p + 3) / 8)`, as `recover_x` computes it. -/
theorem toS_sqrtCandidate (x : List Nat) :
    toS (sqrtCandidate x) = Ed25519Spec.fpow (toS x) ((Ed25519Spec.p + 3) / 8) := by
  unfold sqrtCandidate
  rw [toS_square, sqrt_loop, ← Lean.Grind.Semiring.pow_add, Ed25519Spec.fpow_eq]
  congr 1

/-! ### Points -/

/-- The RFC 8032 point a Brava point stands for. -/
def toP (q : EdPoint) : Ed25519Spec.Point := ⟨toS q.x, toS q.y, toS q.z, toS q.t⟩

theorem identity_eq : toP identity = Ed25519Spec.identity := by
  simp only [toP, identity, toS_zero, toS_one, Ed25519Spec.identity]

/-- `add_points` is RFC 8032 `point_add`, given `twice_d = d + d`. -/
theorem addPoints_eq (P Q : EdPoint) (td : List Nat) (h : toS td = Ed25519Spec.d + Ed25519Spec.d) :
    toP (addPoints P Q td) = Ed25519Spec.pointAdd (toP P) (toP Q) := by
  simp only [toP, addPoints, Ed25519Spec.pointAdd, toS_mul, toS_add, toS_sub, h, Ed25519Spec.Point.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- `cofactor` is `[8]`. -/
theorem cofactor_eq (P : EdPoint) (td : List Nat) (h : toS td = Ed25519Spec.d + Ed25519Spec.d) :
    toP (cofactor P td) = Ed25519Spec.mul8 (toP P) := by
  simp only [cofactor, List.range', List.foldl, Ed25519Spec.mul8, Ed25519Spec.double, addPoints_eq _ _ _ h]

theorem sub_eq_zero (a b : SF) : a - b = 0 ↔ a = b := by grind

/-- `point_matches` is RFC 8032 `point_equal`. -/
theorem pointMatches_eq (P Q : EdPoint) : pointMatches P Q = Ed25519Spec.pointEqual (toP P) (toP Q) := by
  unfold pointMatches Ed25519Spec.pointEqual
  rw [fieldMatches_eq, fieldMatches_eq]
  simp only [toP, toS_mul, sub_eq_zero, decide_eq_true_eq, Bool.decide_and]

/-! ### `multiply_point` is `point_mul` -/

open Ed25519Spec (Point pointAdd pointMulAux fromLE)

/-- `n` iterations of the `point_mul` loop body on `(Q, P)` with scalar `s`,
without its `s > 0` exit test. -/
def runBits : Nat → Nat → Point × Point → Point × Point
  | 0, _, st => st
  | n + 1, s, st => runBits n (s / 2) (if s % 2 = 1 then pointAdd st.1 st.2 else st.1, pointAdd st.2 st.2)

theorem runBits_add (st : Point × Point) : ∀ m n s, runBits (m + n) s st = runBits n (s / 2 ^ m) (runBits m s st) := by
  intro m
  induction m generalizing st with
  | zero => intro n s; simp [runBits]
  | succ m ih =>
    intro n s
    rw [show m + 1 + n = (m + n) + 1 by omega, runBits, ih, runBits, Nat.div_div_eq_div_mul, ← Nat.pow_succ']

theorem runBits_mod (st : Point × Point) : ∀ m s, runBits m s st = runBits m (s % 2 ^ m) st := by
  intro m
  induction m generalizing st with
  | zero => intro s; rfl
  | succ m ih =>
    intro s
    rw [runBits, runBits, ih, ih (s := s % 2 ^ (m + 1) / 2)]
    have e1 : s % 2 ^ (m + 1) % 2 = s % 2 := Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : 1 ≤ m + 1))
    have e2 : s % 2 ^ (m + 1) / 2 % 2 ^ m = s / 2 % 2 ^ m := by
      rw [Nat.pow_succ', Nat.mod_mul_right_div_self, Nat.mod_mod]
    rw [e1, e2]

theorem pointMulAux_fuel : ∀ f g s (P Q : Point), s ≤ f → s ≤ g → pointMulAux f s P Q = pointMulAux g s P Q := by
  intro f
  induction f with
  | zero =>
    intro g s P Q hf _
    rw [show s = 0 by omega]
    cases g <;> simp [pointMulAux]
  | succ f ih =>
    intro g s P Q hf hg
    cases g with
    | zero => rw [show s = 0 by omega]; simp [pointMulAux]
    | succ g =>
      unfold pointMulAux
      by_cases s0 : s = 0
      · rw [if_pos s0, if_pos s0]
      · rw [if_neg s0, if_neg s0, ih g _ _ _ (by omega) (by omega)]

/-- With enough bits, the loop is `point_mul`'s. -/
theorem runBits_pointMul : ∀ n s (Q P : Point), s < 2 ^ n → (runBits n s (Q, P)).1 = pointMulAux s s P Q := by
  intro n
  induction n with
  | zero => intro s Q P h; rw [show s = 0 by simp at h; omega]; rfl
  | succ n ih =>
    intro s Q P h
    rw [runBits]
    simp only
    rw [ih _ _ _ (by rw [Nat.pow_succ] at h; omega)]
    by_cases s0 : s = 0
    · subst s0; simp [pointMulAux]
    · obtain ⟨f, rfl⟩ : ∃ f, s = f + 1 := ⟨s - 1, by omega⟩
      rw [show pointMulAux (f + 1) (f + 1) P Q = if f + 1 = 0 then Q else pointMulAux f ((f + 1) / 2) (pointAdd P P)
          (if (f + 1) % 2 = 1 then pointAdd Q P else Q) from rfl, if_neg s0,
        pointMulAux_fuel f ((f + 1) / 2) _ _ _ (by omega) (Nat.le_refl _)]

def toP2 (st : EdPoint × EdPoint) : Point × Point := (toP st.1, toP st.2)

theorem foldl_mulBit (td : List Nat) (h : toS td = Ed25519Spec.d + Ed25519Spec.d) :
    ∀ (xs : List Nat) (Q P : EdPoint) (s : Nat),
      toP2 ((xs.foldl (mulBit td) (Q, P, s)).1, (xs.foldl (mulBit td) (Q, P, s)).2.1) =
        runBits xs.length s (toP Q, toP P) := by
  intro xs
  induction xs with
  | nil => intro Q P s; rfl
  | cons x xs ih =>
    intro Q P s
    rw [List.foldl_cons, show mulBit td (Q, P, s) x = (if s &&& 1 = 1 then addPoints Q P td else Q,
      addPoints P P td, s >>> 1) from rfl, ih, List.length_cons, runBits]
    have e1 : s >>> 1 = s / 2 := by rw [Nat.shiftRight_eq_div_pow]
    have e2 : (s &&& 1 = 1) ↔ s % 2 = 1 := by rw [Nat.and_one_is_mod]
    rw [e1, addPoints_eq _ _ _ h]
    by_cases odd : s % 2 = 1
    · rw [if_pos (e2.mpr odd), if_pos odd, addPoints_eq _ _ _ h]
    · rw [if_neg (fun c => odd (e2.mp c)), if_neg odd]

theorem mulOctet_eq (td : List Nat) (h : toS td = Ed25519Spec.d + Ed25519Spec.d) (st : EdPoint × EdPoint) (octet : Nat) :
    toP2 (mulOctet td st octet) = runBits 8 octet (toP2 st) := by
  unfold mulOctet
  exact foldl_mulBit td h _ _ _ _

theorem foldl_mulOctet (td : List Nat) (h : toS td = Ed25519Spec.d + Ed25519Spec.d) :
    ∀ (bytes : List Nat) (st : EdPoint × EdPoint), (∀ b ∈ bytes, b < 256) →
      toP2 (bytes.foldl (mulOctet td) st) = runBits (8 * bytes.length) (fromLE bytes) (toP2 st) := by
  intro bytes
  induction bytes with
  | nil => intro st _; rfl
  | cons b bs ih =>
    intro st hb
    have b256 := hb b (by simp)
    rw [List.foldl_cons, ih _ (fun x hx => hb x (List.mem_cons_of_mem _ hx)), mulOctet_eq td h,
      List.length_cons, show 8 * (bs.length + 1) = 8 + 8 * bs.length by omega, runBits_add, Ed25519Spec.fromLE]
    congr 1
    · rw [show (2 : Nat) ^ 8 = 256 by rfl]; omega
    · rw [runBits_mod _ 8 (b + 256 * fromLE bs), show (2 : Nat) ^ 8 = 256 by rfl]
      congr 1; omega

theorem fromLE_lt : ∀ (bytes : List Nat), (∀ b ∈ bytes, b < 256) → fromLE bytes < 2 ^ (8 * bytes.length) := by
  intro bytes
  induction bytes with
  | nil => intro _; simp [Ed25519Spec.fromLE]
  | cons b bs ih =>
    intro hb
    have b256 := hb b (by simp)
    have r := ih (fun x hx => hb x (List.mem_cons_of_mem _ hx))
    rw [Ed25519Spec.fromLE, List.length_cons, show 8 * (bs.length + 1) = 8 * bs.length + 8 by omega,
      Nat.pow_add, show (2 : Nat) ^ 8 = 256 by rfl]
    have : fromLE bs + 1 ≤ 2 ^ (8 * bs.length) := r
    have := Nat.mul_le_mul_right 256 this
    omega

/-- `multiply_point` is RFC 8032 `point_mul` of the little-endian scalar. -/
theorem multiplyPoint_eq (base : EdPoint) (scalar td : List Nat) (h : toS td = Ed25519Spec.d + Ed25519Spec.d)
    (hs : ∀ b ∈ scalar, b < 256) :
    toP (multiplyPoint base scalar td) = Ed25519Spec.pointMul (fromLE scalar) (toP base) := by
  have := foldl_mulOctet td h scalar (identity, base) hs
  unfold multiplyPoint
  rw [show toP (scalar.foldl (mulOctet td) (identity, base)).1 = (toP2 (scalar.foldl (mulOctet td) (identity, base))).1
    from rfl, this, toP2]
  simp only
  rw [identity_eq, runBits_pointMul _ _ _ _ (fromLE_lt scalar hs)]
  rfl

/-! ### `canonical_scalar` is `S < L` -/

/-- The scan from octet `n` down. -/
def scanFrom (a b : List Nat) : Nat → Option Bool
  | 0 => none
  | n + 1 => if a.getD n 0 ≠ b.getD n 0 then some (decide (a.getD n 0 < b.getD n 0)) else scanFrom a b n

theorem foldl_scan_some (bytes : List Nat) (r : Bool) : ∀ xs : List Nat, xs.foldl (scanStep bytes) (some r) = some r := by
  intro xs
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons]; exact ih

theorem foldl_scan (bytes : List Nat) : ∀ m k, k + m = 32 →
    (List.range' k m).foldl (scanStep bytes) none = scanFrom bytes order m := by
  intro m
  induction m with
  | zero => intro k _; rfl
  | succ m ih =>
    intro k hk
    rw [List.range'_succ, List.foldl_cons, scanFrom]
    simp only [scanStep]
    rw [show 32 - k - 1 = m by omega]
    by_cases e : bytes.getD m 0 ≠ order.getD m 0
    · rw [if_pos e, if_pos e, foldl_scan_some]
    · rw [if_neg e, if_neg e, ih (k + 1) (by omega)]

theorem fromLE_append (xs ys : List Nat) : fromLE (xs ++ ys) = fromLE xs + 2 ^ (8 * xs.length) * fromLE ys := by
  induction xs with
  | nil => simp [Ed25519Spec.fromLE]
  | cons x xs ih =>
    rw [List.cons_append, Ed25519Spec.fromLE, Ed25519Spec.fromLE, ih, List.length_cons,
      show 8 * (xs.length + 1) = 8 + 8 * xs.length by omega, Nat.pow_add, show (2 : Nat) ^ 8 = 256 by rfl,
      Nat.mul_add, Nat.mul_assoc]
    omega

theorem take_succ_value (a : List Nat) (n : Nat) (h : n < a.length) :
    fromLE (a.take (n + 1)) = fromLE (a.take n) + 2 ^ (8 * n) * a.getD n 0 := by
  rw [List.take_succ, List.getElem?_eq_getElem h, fromLE_append, List.length_take, Nat.min_eq_left (by omega)]
  simp [Ed25519Spec.fromLE, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem scanFrom_value (a b : List Nat) (ha : ∀ x ∈ a, x < 256) (hb : ∀ x ∈ b, x < 256) :
    ∀ n, n ≤ a.length → n ≤ b.length →
      match scanFrom a b n with
      | none => fromLE (a.take n) = fromLE (b.take n)
      | some c => c = decide (fromLE (a.take n) < fromLE (b.take n)) := by
  intro n
  induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro hna hnb
    have ta := take_succ_value a n (by omega)
    have tb := take_succ_value b n (by omega)
    have la := fromLE_lt (a.take n) (fun x hx => ha x (List.mem_of_mem_take hx))
    have lb := fromLE_lt (b.take n) (fun x hx => hb x (List.mem_of_mem_take hx))
    rw [List.length_take, Nat.min_eq_left (by omega)] at la
    rw [List.length_take, Nat.min_eq_left (by omega)] at lb
    have ih' := ih (by omega) (by omega)
    rw [scanFrom, ta, tb]
    generalize fromLE (a.take n) = va at *
    generalize fromLE (b.take n) = vb at *
    generalize 2 ^ (8 * n) = N at *
    by_cases e : a.getD n 0 ≠ b.getD n 0
    · rw [if_pos e]
      simp only
      apply decide_eq_decide.mpr
      generalize a.getD n 0 = x at *
      generalize b.getD n 0 = y at *
      constructor
      · intro hxy
        have : N * (x + 1) ≤ N * y := Nat.mul_le_mul_left N hxy
        rw [Nat.mul_add] at this
        omega
      · intro hv
        apply Nat.lt_of_not_le
        intro hyx
        have hyx' : y + 1 ≤ x := by omega
        have : N * (y + 1) ≤ N * x := Nat.mul_le_mul_left N hyx'
        rw [Nat.mul_add] at this
        omega
    · rw [if_neg e]
      have e' : a.getD n 0 = b.getD n 0 := by omega
      rw [e']
      revert ih'
      cases scanFrom a b n with
      | none => intro h; simp only at h ⊢; omega
      | some c =>
        intro h
        simp only at h ⊢
        rw [h]
        apply decide_eq_decide.mpr
        constructor <;> intro <;> omega

theorem order_lt : ∀ x ∈ order, x < 256 := by decide

theorem fromLE_order : fromLE order = Ed25519Spec.L := by decide

/-- `canonical_scalar` is the test `S < L` of RFC 8032 §5.1.7 on 32 octets. -/
theorem canonicalScalar_eq (bytes : List Nat) (hb : ∀ x ∈ bytes, x < 256) :
    canonicalScalar bytes = (decide (bytes.length = 32) && decide (fromLE bytes < Ed25519Spec.L)) := by
  unfold canonicalScalar
  by_cases hl : bytes.length = 32
  · rw [if_neg (by omega), foldl_scan bytes 32 0 rfl]
    have v := scanFrom_value bytes order hb order_lt 32 (by omega) (by decide)
    rw [List.take_of_length_le (by omega), List.take_of_length_le (by decide), fromLE_order] at v
    revert v
    cases scanFrom bytes order 32 with
    | none => intro v; simp [hl, v]
    | some c => intro v; simp [hl, v]
  · rw [if_pos hl]; simp [hl]

/-! ### `decode_point` is `point_decompress` -/

theorem fromLE_eq_leNum : ∀ l : List Nat, fromLE l = leNum l
  | [] => rfl
  | b :: bs => by rw [Ed25519Spec.fromLE, leNum, fromLE_eq_leNum bs]

/-- The end of RFC 8032 `recover_x` once `x^2` is computed (`x2` below). -/
def recoverTail (x2 : SF) (sign : Nat) : Option SF :=
  if x2 = 0 then (if sign = 1 then none else some 0) else
  let x := Ed25519Spec.fpow x2 ((Ed25519Spec.p + 3) / 8)
  let x := if x * x - x2 ≠ 0 then x * Ed25519Spec.sqrtM1 else x
  if x * x - x2 ≠ 0 then none else
  some (if x.val % 2 ≠ sign then -x else x)

/-- The sign tests of `decode_point` on elements of `GF(p)`. -/
def finishF (sign : Nat) (c : SF) : Option SF :=
  if sign = 1 ∧ c = 0 then none else some (if c.val % 2 ≠ sign then -c else c)

/-- The end of `decode_point` on elements of `GF(p)`. -/
def bravaTail (x2 : SF) (sign : Nat) : Option SF :=
  let c := Ed25519Spec.fpow x2 ((Ed25519Spec.p + 3) / 8)
  if ¬ c * c = x2 then
    let c := c * Ed25519Spec.sqrtM1
    if ¬ c * c = x2 then none else finishF sign c
  else finishF sign c

theorem fpow_zero_base (e : Nat) (he : 0 < e) : Ed25519Spec.fpow 0 e = 0 := by
  rw [Ed25519Spec.fpow_eq]
  obtain ⟨f, rfl⟩ : ∃ f, e = f + 1 := ⟨e - 1, by omega⟩
  rw [Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.mul_zero]

/-- Brava tests `candidate = 0` where the RFC tests `x^2 = 0`; with the
square-root checks first, the two agree. -/
theorem bravaTail_eq (x2 : SF) (sign : Nat) (hs : sign ≤ 1) : bravaTail x2 sign = recoverTail x2 sign := by
  unfold bravaTail recoverTail finishF
  simp only [ne_eq, sub_eq_zero]
  by_cases z : x2 = 0
  · subst z
    rw [fpow_zero_base _ (by decide)]
    simp only [Lean.Grind.Semiring.mul_zero, if_true, not_true, if_false]
    rcases (by omega : sign = 0 ∨ sign = 1) with rfl | rfl <;> simp
  · rw [if_neg z]
    generalize Ed25519Spec.fpow x2 ((Ed25519Spec.p + 3) / 8) = c
    have nz : ∀ c : SF, c * c = x2 → ¬ c = 0 := by
      intro c h e; subst e; apply z; rw [← h, Lean.Grind.Semiring.mul_zero]
    by_cases h1 : c * c = x2
    · simp only [h1, not_true, if_false, nz c h1, and_false]
    · simp only [h1, not_false_eq_true, if_true]
      by_cases h2 : c * Ed25519Spec.sqrtM1 * (c * Ed25519Spec.sqrtM1) = x2
      · simp only [h2, not_true, if_false, nz _ h2, and_false]
      · simp only [h2, not_false_eq_true, if_true]

theorem neg_eq_zero_sub (c : SF) : 0 - c = -c := by grind

theorem decodeFinish_eq (sign : Nat) (y c : List Nat) :
    (decodeFinish sign y (fieldConstant 1) (fieldConstant 0) c).map toP =
      (finishF sign (toS c)).map (fun x => ⟨x, toS y, 1, x * toS y⟩) := by
  unfold decodeFinish finishF
  dsimp only
  rw [fieldMatches_eq, toS_zero, encodeField_eq, octets_length]
  by_cases h : sign = 1 ∧ toS c = 0
  · rw [if_pos (by simpa using h), if_pos h]; rfl
  · rw [if_neg (by simpa using h), if_neg h, if_neg (by decide)]
    simp only [Option.map_some]
    have e : ((octets 32 (fv c % Field25519.prime)).getD (1 - 1) 0 &&& 1) = (toS c).val % 2 := by
      rw [show (32 : Nat) = 31 + 1 from rfl, octets, Nat.and_one_is_mod, toS_val]
      simp only [Nat.sub_self, List.getD_cons_zero]
      exact Nat.mod_mod_of_dvd _ (by decide)
    rw [e]
    by_cases s : (toS c).val % 2 ≠ sign
    · rw [if_pos s, if_pos s]
      simp only [toP, toS_sub, toS_zero, toS_one, toS_mul, neg_eq_zero_sub]
    · rw [if_neg s, if_neg s]
      simp only [toP, toS_one, toS_mul]

/-- The `x^2` of `decode_point`. -/
theorem decodeTail_eq (sign : Nat) (y par root : List Nat) (hpar : toS par = Ed25519Spec.d)
    (hroot : toS root = Ed25519Spec.sqrtM1) :
    (decodeTail sign y par root).map toP =
      (bravaTail ((toS y * toS y - 1) * Ed25519Spec.inv (Ed25519Spec.d * toS y * toS y + 1)) sign).map
        (fun x => ⟨x, toS y, 1, x * toS y⟩) := by
  unfold decodeTail bravaTail
  have sq : toS (fieldMultiply (fieldSubtract (fieldSquare y) (fieldConstant 1))
      (fieldInverse (fieldAdd (fieldMultiply par (fieldSquare y)) (fieldConstant 1)))) =
      (toS y * toS y - 1) * Ed25519Spec.inv (Ed25519Spec.d * toS y * toS y + 1) := by
    rw [toS_mul, toS_sub, toS_square, toS_one, toS_fieldInverse, toS_add, toS_mul, toS_square, toS_one, hpar,
      Lean.Grind.Semiring.mul_assoc]
  dsimp only
  generalize hsq : fieldMultiply (fieldSubtract (fieldSquare y) (fieldConstant 1))
      (fieldInverse (fieldAdd (fieldMultiply par (fieldSquare y)) (fieldConstant 1))) = square at sq
  rw [fieldMatches_eq, fieldMatches_eq, toS_square, toS_square, toS_mul, hroot, sq]
  have hc := toS_sqrtCandidate square
  rw [sq] at hc
  generalize Ed25519Spec.fpow ((toS y * toS y - 1) * Ed25519Spec.inv (Ed25519Spec.d * toS y * toS y + 1))
    ((Ed25519Spec.p + 3) / 8) = c at hc ⊢
  generalize (toS y * toS y - 1) * Ed25519Spec.inv (Ed25519Spec.d * toS y * toS y + 1) = x2
  rw [hc]
  simp only [Bool.not_eq_true', decide_eq_false_iff_not]
  by_cases h1 : c * c = x2
  · rw [if_neg (fun n => n h1), if_neg (fun n => n h1), decodeFinish_eq, hc]
  · rw [if_pos h1, if_pos h1]
    by_cases h2 : c * Ed25519Spec.sqrtM1 * (c * Ed25519Spec.sqrtM1) = x2
    · rw [if_neg (fun n => n h2), if_neg (fun n => n h2), decodeFinish_eq, toS_mul, hc, hroot]
    · rw [if_pos h2, if_pos h2]; rfl

/-- The ordinate and sign octets of `decode_point` are RFC 8032's
`y & (2^255 - 1)` and `y >> 255`. -/
theorem split32 (bytes : List Nat) (hl : bytes.length = 32) (hb : ∀ b ∈ bytes, b < 256) :
    fromLE (bytes.take (32 - 1) ++ [bytes.getD (32 - 1) 0 &&& 127]) = fromLE bytes % 2 ^ 255 ∧
      bytes.getD (32 - 1) 0 >>> 7 = fromLE bytes / 2 ^ 255 ∧
      (bytes.take (32 - 1) ++ [bytes.getD (32 - 1) 0 &&& 127]).length = 32 ∧
      (∀ b ∈ bytes.take (32 - 1) ++ [bytes.getD (32 - 1) 0 &&& 127], b < 256) := by
  have d31 : bytes.drop 31 = [bytes.getD 31 0] := by
    rw [List.drop_eq_getElem_cons (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    simp [List.drop_eq_nil_of_le, hl]
  have whole : fromLE bytes = fromLE (bytes.take 31) + 2 ^ 248 * bytes.getD 31 0 := by
    conv => lhs; rw [← List.take_append_drop 31 bytes]
    rw [fromLE_append, d31, List.length_take, Nat.min_eq_left (by omega)]
    simp [Ed25519Spec.fromLE]
  have low := fromLE_lt (bytes.take 31) (fun x hx => hb x (List.mem_of_mem_take hx))
  rw [List.length_take, Nat.min_eq_left (by omega)] at low
  have top : bytes.getD 31 0 < 256 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    exact hb _ (List.getElem_mem _)
  have m : bytes.getD 31 0 &&& 127 = bytes.getD 31 0 % 128 := by
    rw [show (127 : Nat) = 2 ^ 7 - 1 from rfl, WordLemmas.mask_eq_mod]
  have s : bytes.getD 31 0 >>> 7 = bytes.getD 31 0 / 128 := WordLemmas.shr_eq_div _ 7
  simp only [Nat.reduceSub]
  rw [m, s, fromLE_append, whole, List.length_take, Nat.min_eq_left (by omega)]
  simp only [Ed25519Spec.fromLE, List.length_append, List.length_take, List.length_cons, List.length_nil,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  generalize fromLE (bytes.take 31) = L at low ⊢
  generalize bytes.getD 31 0 = x at top ⊢
  refine ⟨by omega, by omega, by omega, ?_⟩
  intro b hb'
  rcases hb' with hb' | rfl
  · exact hb b (List.mem_of_mem_take hb')
  · omega

/-- `decode_point` is RFC 8032 `point_decompress` (§5.1.3), given the
decoded `d` and `sqrt(-1)`. -/
theorem decodePoint_eq (bytes par root : List Nat) (hb : ∀ b ∈ bytes, b < 256) (hpar : toS par = Ed25519Spec.d)
    (hroot : toS root = Ed25519Spec.sqrtM1) :
    (decodePoint bytes par root).map toP = Ed25519Spec.decompress bytes := by
  unfold decodePoint Ed25519Spec.decompress
  by_cases hl' : bytes.length ≠ 32
  · rw [if_pos hl', if_pos hl']; rfl
  have hl : bytes.length = 32 := by omega
  rw [if_neg hl', if_neg hl']
  dsimp only
  have nlt : fromLE bytes < 2 ^ 256 := by have := fromLE_lt bytes hb; rwa [hl] at this
  obtain ⟨e1, e2, e3, e4⟩ := split32 bytes hl hb
  generalize bytes.take (32 - 1) ++ [bytes.getD (32 - 1) 0 &&& 127] = ord at e1 e3 e4 ⊢
  rw [e2]
  generalize fromLE bytes = n at e1 nlt ⊢
  have hd : decodeField ord = some (decodeFixed ord) := by
    unfold decodeField; rw [if_neg (fun h => h e3)]
  rw [hd]
  simp only [Option.isSome_some, Bool.not_true, Bool.false_eq_true, false_or, Option.getD_some]
  have fvd : fv (decodeFixed ord) = n % 2 ^ 255 := by
    rw [fv_decodeFixed ord e3 e4, ← fromLE_eq_leNum, e1, Nat.mod_mod]
  have pp : Ed25519Spec.p = Field25519.prime := rfl
  have pl : Field25519.prime < 2 ^ 255 := by decide
  have key : encodeField (decodeFixed ord) = ord ↔ n % 2 ^ 255 < Ed25519Spec.p := by
    rw [encodeField_eq, fvd]
    conv => lhs; rhs; rw [← octets_leNum ord e4, e3, ← fromLE_eq_leNum, e1]
    have m1 : n % 2 ^ 255 < 2 ^ 255 := Nat.mod_lt _ (by decide)
    have big : (2 : Nat) ^ 255 < 256 ^ 32 := by decide
    rw [octets_eq_iff _ _ _ (by have := Nat.mod_lt (n % 2 ^ 255) (show 0 < Field25519.prime by decide); omega)
      (by omega), pp]
    constructor
    · intro h; rw [← h]; exact Nat.mod_lt _ (by decide)
    · intro h; exact Nat.mod_eq_of_lt h
  unfold Ed25519Spec.recoverX
  by_cases hy : n % 2 ^ 255 < Ed25519Spec.p
  · rw [if_neg (fun h => h (key.mpr hy)), if_neg (by omega), decodeTail_eq _ _ _ _ hpar hroot]
    have ty : toS (decodeFixed ord) = Fin.ofNat Ed25519Spec.p (n % 2 ^ 255) := by
      apply Fin.ext; rw [toS_val, fvd, Fin.val_ofNat, pp]
    rw [ty]
    dsimp only
    rw [bravaTail_eq _ _ (by omega)]
    unfold recoverTail
    cases (if (Fin.ofNat Ed25519Spec.p (n % 2 ^ 255) * Fin.ofNat Ed25519Spec.p (n % 2 ^ 255) - 1) *
      Ed25519Spec.inv (Ed25519Spec.d * Fin.ofNat Ed25519Spec.p (n % 2 ^ 255) * Fin.ofNat Ed25519Spec.p (n % 2 ^ 255) + 1) = 0
      then (if n / 2 ^ 255 = 1 then none else some 0) else _ : Option SF) <;> rfl
  · rw [if_pos (fun h => hy (key.mp h)), if_pos (by omega)]; rfl

/-! ### `verify_ed25519` -/

theorem decodeField_32 (bytes : List Nat) (h : bytes.length = 32) : decodeField bytes = some (decodeFixed bytes) := by
  unfold decodeField; rw [if_neg (fun e => e h)]

/-- `CURVE_D` decodes to RFC 8032's `d`. -/
theorem curveD_eq : toS (decodeFixed curveD) = Ed25519Spec.d := by
  apply Fin.ext
  rw [toS_val, fv_decodeFixed curveD rfl (by decide), Ed25519Spec.d_val]
  decide

/-- `SQRT_MINUS_ONE` decodes to RFC 8032's `modp_sqrt_m1`. -/
theorem sqrtMinusOne_eq : toS (decodeFixed sqrtMinusOne) = Ed25519Spec.sqrtM1 := by
  apply Fin.ext
  rw [toS_val, fv_decodeFixed sqrtMinusOne rfl (by decide)]
  decide +kernel

/-- `BASEPOINT` decodes to RFC 8032's `B`. -/
theorem decompress_basepoint : Ed25519Spec.decompress basepoint = some Ed25519Spec.B := by decide +kernel

theorem sha512_octets (m : List Nat) : ∀ b ∈ Sha512Spec.sha512 m, b < 256 := by
  intro b hb
  unfold Sha512Spec.sha512 at hb
  obtain ⟨w, _, hw⟩ := List.mem_flatMap.mp hb
  unfold Sha512Spec.wordOctets at hw
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp hw
  exact Nat.mod_lt _ (by decide)

/-- RFC 8032 §5.1.7 verification as Brava performs it, in the vocabulary
of `Ed25519Spec`: the cofactored equation with `[k]([8]A)` in place of
`[8]([k]A)`, small-order `A` and `R` rejected, and the message at most
`MAX_LENGTH - 64` octets. -/
def verifyStrict (pk M sig : List Nat) : Bool :=
  if (pk.length ≠ 32 ∨ sig.length ≠ 64) ∨ M.length > maxLength - 64 then false else
  if ¬ fromLE (sig.drop 32) < Ed25519Spec.L then false else
  match Ed25519Spec.decompress (sig.take 32), Ed25519Spec.decompress pk with
  | some R, some A =>
    if Ed25519Spec.pointEqual (Ed25519Spec.mul8 A) Ed25519Spec.identity = true ∨
        Ed25519Spec.pointEqual (Ed25519Spec.mul8 R) Ed25519Spec.identity = true then false else
    let k := fromLE (Sha512Spec.sha512 (sig.take 32 ++ pk ++ M))
    Ed25519Spec.pointEqual (Ed25519Spec.mul8 (Ed25519Spec.pointMul (fromLE (sig.drop 32)) Ed25519Spec.B))
      (Ed25519Spec.pointAdd (Ed25519Spec.mul8 R) (Ed25519Spec.pointMul k (Ed25519Spec.mul8 A)))
  | _, _ => false

theorem decode_some (bytes par root : List Nat) (hb : ∀ b ∈ bytes, b < 256) (hpar : toS par = Ed25519Spec.d)
    (hroot : toS root = Ed25519Spec.sqrtM1) (P : Ed25519Spec.Point) (h : Ed25519Spec.decompress bytes = some P) :
    ∃ q, decodePoint bytes par root = some q ∧ toP q = P := by
  have e := decodePoint_eq bytes par root hb hpar hroot
  rw [h] at e
  revert e
  cases decodePoint bytes par root with
  | none => intro e; cases e
  | some q => intro e; exact ⟨q, rfl, Option.some.inj e⟩

theorem decode_none (bytes par root : List Nat) (hb : ∀ b ∈ bytes, b < 256) (hpar : toS par = Ed25519Spec.d)
    (hroot : toS root = Ed25519Spec.sqrtM1) (h : Ed25519Spec.decompress bytes = none) :
    decodePoint bytes par root = none := by
  have e := decodePoint_eq bytes par root hb hpar hroot
  rw [h] at e
  revert e
  cases decodePoint bytes par root with
  | none => intro _; rfl
  | some q => intro e; cases e

/-- `verify_ed25519` is `verifyStrict`, for octet inputs. -/
theorem verifyEd25519_eq (pk M sig : List Nat) (hpk : ∀ b ∈ pk, b < 256) (hM : ∀ b ∈ M, b < 256)
    (hsig : ∀ b ∈ sig, b < 256) : verifyEd25519 pk M sig = verifyStrict pk M sig := by
  unfold verifyEd25519 verifyStrict
  by_cases h1 : (pk.length ≠ 32 ∨ sig.length ≠ 64) ∨ M.length > maxLength - 64
  · rw [if_pos h1, if_pos h1]
  rw [if_neg h1, if_neg h1]
  have hsl : sig.length = 64 := by omega
  have hpl : pk.length = 32 := by omega
  have hml : M.length ≤ maxLength - 64 := by omega
  dsimp only
  have hdrop : ∀ b ∈ sig.drop 32, b < 256 := fun b h => hsig b (List.mem_of_mem_drop h)
  have htake : ∀ b ∈ sig.take 32, b < 256 := fun b h => hsig b (List.mem_of_mem_take h)
  rw [show sig.length - 32 = 32 by omega, canonicalScalar_eq _ hdrop]
  simp only [List.length_drop, hsl, Nat.reduceSub, decide_true, Bool.true_and]
  by_cases h2' : ¬ fromLE (sig.drop 32) < Ed25519Spec.L
  · rw [if_pos (by simpa using h2'), if_pos h2']
  have h2 : fromLE (sig.drop 32) < Ed25519Spec.L := by omega
  rw [if_neg (by simpa using h2), if_neg h2', decodeField_32 curveD rfl,
    decodeField_32 sqrtMinusOne rfl]
  simp only [Option.isSome_some, Bool.not_true, Bool.false_eq_true, or_self, if_false, Option.getD_some]
  obtain ⟨bp, hbp, hbB⟩ := decode_some basepoint _ _ (by decide) curveD_eq sqrtMinusOne_eq _ decompress_basepoint
  rw [hbp]
  have td : toS (fieldAdd (decodeFixed curveD) (decodeFixed curveD)) = Ed25519Spec.d + Ed25519Spec.d := by
    rw [toS_add, curveD_eq]
  cases hR : Ed25519Spec.decompress (sig.take 32) with
  | none =>
    rw [decode_none _ _ _ htake curveD_eq sqrtMinusOne_eq hR]
    simp
  | some R =>
    obtain ⟨r, hr, hrR⟩ := decode_some _ _ _ htake curveD_eq sqrtMinusOne_eq _ hR
    rw [hr]
    cases hA : Ed25519Spec.decompress pk with
    | none =>
      rw [decode_none _ _ _ hpk curveD_eq sqrtMinusOne_eq hA]
      simp
    | some A =>
      obtain ⟨a, ha, haA⟩ := decode_some _ _ _ hpk curveD_eq sqrtMinusOne_eq _ hA
      rw [ha]
      simp only [Option.isSome_some, Bool.not_true, Bool.false_eq_true, or_self, if_false, Option.getD_some]
      rw [pointMatches_eq, pointMatches_eq, cofactor_eq _ _ td, cofactor_eq _ _ td, identity_eq, hrR, haA]
      by_cases h3 : Ed25519Spec.pointEqual (Ed25519Spec.mul8 A) Ed25519Spec.identity = true ∨
          Ed25519Spec.pointEqual (Ed25519Spec.mul8 R) Ed25519Spec.identity = true
      · rw [if_pos h3, if_pos h3]
      rw [if_neg h3, if_neg h3]
      have hbytes : ∀ b ∈ sig.take 32 ++ pk ++ M, b < 256 := by
        intro b hb
        simp only [List.mem_append] at hb
        rcases hb with (hb | hb) | hb
        · exact htake b hb
        · exact hpk b hb
        · exact hM b hb
      have hlen : (sig.take 32 ++ pk ++ M).length * 8 < 2 ^ 64 := by
        simp only [List.length_append, List.length_take, hpl]
        simp only [maxLength] at hml
        omega
      rw [Sha512Impl.sha512Bytes_eq _ hbytes hlen, pointMatches_eq, cofactor_eq _ _ td,
        multiplyPoint_eq _ _ _ td hdrop, addPoints_eq _ _ _ td, multiplyPoint_eq _ _ _ td (sha512_octets _),
        cofactor_eq _ _ td, cofactor_eq _ _ td, hbB, hrR, haA]

/-! ### `GF(p)` is a field -/

open Ed25519Spec (fpow)

theorem val_pow (x : SF) : ∀ n : Nat, (x ^ n).val = x.val ^ n % Ed25519Spec.p := by
  intro n
  induction n with
  | zero => rw [Lean.Grind.Semiring.pow_zero, Nat.pow_zero]; rfl
  | succ n ih => rw [Lean.Grind.Semiring.pow_succ, Fin.val_mul, ih, Nat.pow_succ, Nat.mod_mul_mod]

/-- Fermat's little theorem in `GF(p)` (`p` is prime: `Ed25519Certificates`). -/
theorem fermatF (x : SF) (hx : x ≠ 0) : x ^ (Ed25519Spec.p - 1) = 1 := by
  apply Fin.ext
  rw [val_pow]
  have h := P256Prime.fermat Ed25519Certificates.prime_p (a := x.val)
    (by rw [Nat.mod_eq_of_lt (show x.val < 2 ^ 255 - 19 from x.isLt)]; intro e; exact hx (Fin.ext e))
  exact h

theorem mul_inv (x : SF) (hx : x ≠ 0) : x * Ed25519Spec.inv x = 1 := by
  unfold Ed25519Spec.inv
  rw [Ed25519Spec.fpow_eq, Lean.Grind.CommSemiring.mul_comm, ← Lean.Grind.Semiring.pow_succ,
    show Ed25519Spec.p - 2 + 1 = Ed25519Spec.p - 1 by decide, fermatF x hx]

theorem inv_zero : Ed25519Spec.inv 0 = 0 := fpow_zero_base _ (by decide)

theorem mul_eq_zero (a b : SF) (h : a * b = 0) : a = 0 ∨ b = 0 := by
  have v := congrArg Fin.val h
  rw [Fin.val_mul] at v
  have dvd : Ed25519Spec.p ∣ a.val * b.val := Nat.dvd_of_mod_eq_zero v
  rcases P256Prime.prime_dvd_mul Ed25519Certificates.prime_p dvd with ha | hb
  · left; apply Fin.ext; exact Nat.eq_zero_of_dvd_of_lt ha a.isLt
  · right; apply Fin.ext; exact Nat.eq_zero_of_dvd_of_lt hb b.isLt

theorem mul_pow (a b : SF) : ∀ n : Nat, (a * b) ^ n = a ^ n * b ^ n := by
  intro n
  induction n with
  | zero => rw [Lean.Grind.Semiring.pow_zero, Lean.Grind.Semiring.pow_zero, Lean.Grind.Semiring.pow_zero,
      Lean.Grind.Semiring.mul_one]
  | succ n ih =>
    rw [Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_succ, ih]
    grind

/-- Euler's criterion data: `d` is not a square (`d^((p-1)/2) = -1`) and
`(-1)^((p-1)/2) = 1`. -/
theorem d_euler : fpow Ed25519Spec.d ((Ed25519Spec.p - 1) / 2) = -1 := by decide +kernel

theorem minus_one_euler : fpow (-1) ((Ed25519Spec.p - 1) / 2) = 1 := by decide +kernel

/-- The denominator `d y^2 + 1` of `recover_x` never vanishes. -/
theorem denominator_ne (y : SF) : Ed25519Spec.d * y * y + 1 ≠ 0 := by
  intro h
  have e : Ed25519Spec.d * (y * y) = -1 := by grind
  have y0 : y ≠ 0 := by
    intro z; subst z
    have one : (1 : SF) = 0 := by
      rw [← h, Lean.Grind.Semiring.mul_zero, Lean.Grind.AddCommMonoid.zero_add]
    exact absurd (congrArg Fin.val one) (by decide)
  have : (Ed25519Spec.d * (y * y)) ^ ((Ed25519Spec.p - 1) / 2) = (-1 : SF) ^ ((Ed25519Spec.p - 1) / 2) := by
    rw [e]
  rw [mul_pow, Ed25519Spec.pow_two_mul, show 2 * ((Ed25519Spec.p - 1) / 2) = Ed25519Spec.p - 1 by decide,
    fermatF y y0, Lean.Grind.Semiring.mul_one, ← Ed25519Spec.fpow_eq, ← Ed25519Spec.fpow_eq, d_euler,
    minus_one_euler] at this
  exact absurd this (by decide)

/-! ### Decoded points are on the curve -/

/-- An affine point of the curve `-x^2 + y^2 = 1 + d x^2 y^2` in extended
coordinates, as `point_decompress` returns it. -/
def OnCurve (P : Ed25519Spec.Point) : Prop :=
  P.z = 1 ∧ P.t = P.x * P.y ∧ -(P.x * P.x) + P.y * P.y = 1 + Ed25519Spec.d * (P.x * P.x) * (P.y * P.y)

theorem recoverTail_sq (x2 x : SF) (sign : Nat) (h : recoverTail x2 sign = some x) : x * x = x2 := by
  unfold recoverTail at h
  by_cases z : x2 = 0
  · rw [if_pos z] at h
    by_cases s : sign = 1
    · rw [if_pos s] at h; cases h
    · rw [if_neg s] at h; cases h; rw [z]; grind
  · rw [if_neg z] at h
    dsimp only at h
    generalize (if fpow x2 ((Ed25519Spec.p + 3) / 8) * fpow x2 ((Ed25519Spec.p + 3) / 8) - x2 ≠ 0 then
      fpow x2 ((Ed25519Spec.p + 3) / 8) * Ed25519Spec.sqrtM1 else fpow x2 ((Ed25519Spec.p + 3) / 8)) = c at h
    by_cases e : c * c - x2 ≠ 0
    · rw [if_pos e] at h; cases h
    · rw [if_neg e] at h
      have cc : c * c = x2 := by grind
      by_cases s : c.val % 2 ≠ sign
      · rw [if_pos s] at h; cases h; grind
      · rw [if_neg s] at h; cases h; exact cc

theorem decompress_onCurve (s : List Nat) (P : Ed25519Spec.Point) (h : Ed25519Spec.decompress s = some P) :
    OnCurve P := by
  unfold Ed25519Spec.decompress at h
  by_cases hl : s.length ≠ 32
  · rw [if_pos hl] at h; cases h
  rw [if_neg hl] at h
  dsimp only at h
  generalize hr : Ed25519Spec.recoverX (fromLE s % 2 ^ 255) (fromLE s / 2 ^ 255) = r at h
  cases r with
  | none => cases h
  | some x =>
    cases h
    unfold Ed25519Spec.recoverX at hr
    by_cases hy : fromLE s % 2 ^ 255 ≥ Ed25519Spec.p
    · rw [if_pos hy] at hr; cases hr
    rw [if_neg hy] at hr
    dsimp only at hr
    generalize Fin.ofNat Ed25519Spec.p (fromLE s % 2 ^ 255) = Y at hr ⊢
    have sq := recoverTail_sq _ _ _ hr
    have D := denominator_ne Y
    have inv := mul_inv _ D
    refine ⟨rfl, rfl, ?_⟩
    simp only
    have key : x * x * (Ed25519Spec.d * Y * Y + 1) = Y * Y - 1 := by
      rw [sq, Lean.Grind.Semiring.mul_assoc, Lean.Grind.CommSemiring.mul_comm (Ed25519Spec.inv _), inv,
        Lean.Grind.Semiring.mul_one]
    grind

end NetCrypto.Ed25519Impl
