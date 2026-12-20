import NetCrypto.Ed25519Group
import NetCrypto.Ed25519Scalar

/-!
# Brava Ed25519 signing (`standard_source/NetEd25519`), the model

Finding #2241, step S3 of `docs/implement/net_server_plan.md`. Each
definition transcribes one Brava function of the signing half of
`net_ed25519.brava` (or one loop body of it); `tools/check_ed25519_sign.py`
proves each equal to the translation of the source text
(`Ed25519SignSource.lean`).

Main theorems:

* `choosePoint_toP`: the masked selection picks `right` for flag 1 and
  `left` for flag 0 (as points of `GF(p)`);
* `multiplySecret_eq`: the constant-time ladder `multiply_secret` is RFC
  8032 `point_mul` of the little-endian scalar, exactly as the
  variable-time `multiply_point` is;
* `encodePoint_eq`: `encode_point` is RFC 8032 `point_compress`;
* `secretScalar_eq`: `secret_scalar` is the pruning of RFC 8032 §5.1.5
  step 2;
* `addScalar_eq`, `reduceScalar_eq`, `multiplyScalar_eq`: the byte-level
  scalar arithmetic is addition, reduction and multiplication modulo `L`;
* `signature_verified`: `ed25519_signature` returns only signatures that
  `verify_ed25519` accepted with the public key of the seed
  (verify-after-sign);
* `signingPublic_spec`: `ed25519_signing_public` is RFC 8032 §5.1.5
  (`rfcPublic`);
* `signature_spec`: on a 32-octet key and a message of at most
  `MAX_LENGTH - 64` octets, `ed25519_signature` is RFC 8032 §5.1.6 `sign`
  (`rfcSign`) when RFC 8032 §5.1.7 (cofactored) accepts it and neither `A`
  nor `R` has small order, and `NONE` otherwise;
* `signature_rfc`: a returned signature is `rfcSign` and passes
  `Ed25519Spec.verify` with `rfcPublic`.

Not proven here: that the guard always passes (the group-law argument that
an honest signature verifies, and that `R = r·B` is not of small order,
which fails only for `r ≡ 0 (mod L)`); the RFC vectors and the 10,000
cross-verified signatures of the qualification record are the evidence for
that, and the guard turns any failure into `NONE`, never into a wrong
signature.
-/
namespace NetCrypto.Ed25519Sign
open NetCrypto.Field25519Impl NetCrypto.Ed25519Impl
open NetCrypto.Ed25519Group (smallOrder verifyEd25519_rfc)
open Ed25519Spec (Point pointAdd pointMul fromLE L)

/-! ### The Brava functions -/

/-- `ZERO_SCALAR`. -/
def zeroScalar : List Nat := List.replicate 32 0

/-- `octet_at`: the octet at a 1-based index, 0 past the end. -/
def octetAt (bytes : List Nat) (index : Nat) : Nat :=
  match bytes[index - 1]? with
  | some octet => octet
  | none => 0

/-- `secret_scalar`. -/
def secretScalar (expanded : List Nat) : List Nat :=
  let low := expanded.take 32
  let first := octetAt low 1 &&& 248
  let last := (octetAt low 32 &&& 63) ||| 64
  [first] ++ (low.take (32 - 1)).drop ((low.take (32 - 1)).length - (32 - 2)) ++ [last]

/-- `choose_field`. -/
def chooseField (left right : List Nat) (flag : Nat) : List Nat := (swapFields left right flag).1

/-- `choose_point`. -/
def choosePoint (left right : EdPoint) (flag : Nat) : EdPoint :=
  ⟨chooseField left.x right.x flag, chooseField left.y right.y flag, chooseField left.z right.z flag,
    chooseField left.t right.t flag⟩

/-- One step of the inner loop of `multiply_secret`: `(result, multiple, bits)`. -/
def secBit (twiceD : List Nat) (st : EdPoint × EdPoint × Nat) (_ : Nat) : EdPoint × EdPoint × Nat :=
  let flag := st.2.2 &&& 1
  (choosePoint st.1 (addPoints st.1 st.2.1 twiceD) flag, addPoints st.2.1 st.2.1 twiceD, st.2.2 >>> 1)

/-- One step of the outer loop of `multiply_secret`: `(result, multiple)`. -/
def secOctet (twiceD : List Nat) (st : EdPoint × EdPoint) (octet : Nat) : EdPoint × EdPoint :=
  let r := (List.range' 1 8).foldl (secBit twiceD) (st.1, st.2, octet)
  (r.1, r.2.1)

/-- `multiply_secret`. -/
def multiplySecret (base : EdPoint) (scalar : List Nat) (twiceD : List Nat) : EdPoint :=
  (scalar.foldl (secOctet twiceD) (identity, base)).1

/-- `encode_point`. -/
def encodePoint (point : EdPoint) : List Nat :=
  let inverse := fieldInverse point.z
  let xOctets := encodeField (fieldMultiply point.x inverse)
  let yOctets := encodeField (fieldMultiply point.y inverse)
  let sign := (octetAt xOctets 1 &&& 1) <<< 7
  yOctets.take (32 - 1) ++ [octetAt yOctets 32 ||| sign]

/-- `encode_multiple`. -/
def encodeMultiple (scalar : List Nat) : List Nat :=
  let parameter := decodeFixed curveD
  let root := decodeFixed sqrtMinusOne
  let base := decodePoint basepoint parameter root
  if !base.isSome then [] else
  encodePoint (multiplySecret (base.getD default) scalar (fieldAdd parameter parameter))

/-- `add_octets`. -/
def addOctets (left right carry : Nat) : Nat := ((left &&& 255) + (right &&& 255) + (carry &&& 1)) &&& 511

/-- One step of the loop of `add_scalar`: `(carry, borrow, unreduced, reduced)`. -/
def addStep (left right : List Nat) (st : Nat × Nat × List Nat × List Nat) (index : Nat) :
    Nat × Nat × List Nat × List Nat :=
  let sum := addOctets (octetAt left index) (octetAt right index) st.1
  let digit := sum &&& 255
  let difference := addOctets digit (octetAt order index ^^^ 255) (st.2.1 ^^^ 1)
  ((sum >>> 8) &&& 1, ((difference >>> 8) &&& 1) ^^^ 1, st.2.2.1 ++ [digit], st.2.2.2 ++ [difference &&& 255])

/-- `select_scalar`: `left` where the mask is 255, `right` where it is 0. -/
def selectScalar (left right : List Nat) (mask : Nat) : List Nat :=
  (List.range' 1 32).foldl (fun output index =>
    output ++ [octetAt right index ^^^ ((octetAt left index ^^^ octetAt right index) &&& mask)]) []

/-- `add_scalar`. -/
def addScalar (left right : List Nat) (initialCarry : Nat) : List Nat :=
  let r := (List.range' 1 32).foldl (addStep left right) (initialCarry, 0, [], [])
  selectScalar r.2.2.1 r.2.2.2 (255 * r.2.1)

/-- The inner loop body of `reduce_scalar`. -/
def reduceBit (octet : Nat) (result : List Nat) (bit : Nat) : List Nat :=
  addScalar result result ((octet >>> (7 - bit)) &&& 1)

/-- The outer loop body of `reduce_scalar`. -/
def reduceOctet (bytes result : List Nat) (index : Nat) : List Nat :=
  (List.range' 0 8).foldl (reduceBit (octetAt bytes (bytes.length + 1 - index))) result

/-- `reduce_scalar`. -/
def reduceScalar (bytes : List Nat) : List Nat :=
  (List.range' 1 bytes.length).foldl (reduceOctet bytes) zeroScalar

/-- The inner loop body of `multiply_scalar`. -/
def multiplyBit (left : List Nat) (octet : Nat) (result : List Nat) (bit : Nat) : List Nat :=
  addScalar (addScalar result result 0) (selectScalar left zeroScalar (255 * ((octet >>> (7 - bit)) &&& 1))) 0

/-- The outer loop body of `multiply_scalar`. -/
def multiplyOctet (left right result : List Nat) (index : Nat) : List Nat :=
  (List.range' 0 8).foldl (multiplyBit left (octetAt right (32 + 1 - index))) result

/-- `multiply_scalar`. -/
def multiplyScalar (left right : List Nat) : List Nat :=
  (List.range' 1 32).foldl (multiplyOctet left right) zeroScalar

/-- `ed25519_signing_public`. -/
def signingPublic (seed : List Nat) : Option (List Nat) :=
  if seed.length ≠ 32 then none else
  some (encodeMultiple (secretScalar (Sha512Impl.sha512Bytes seed)))

/-- `ed25519_signature`: RFC 8032 §5.1.6, then verify-after-sign. -/
def signature (seed message : List Nat) : Option (List Nat) :=
  if seed.length ≠ 32 ∨ message.length > 2 ^ 32 - 64 then none else
  let expanded := Sha512Impl.sha512Bytes seed
  let scalar := secretScalar expanded
  let publicKey := encodeMultiple scalar
  let pfx := expanded.drop (expanded.length - 32)
  let nonce := reduceScalar (Sha512Impl.sha512Bytes (pfx ++ message))
  let commitment := encodeMultiple nonce
  let challenge := Sha512Impl.sha512Bytes (commitment ++ publicKey ++ message)
  let product := multiplyScalar (reduceScalar scalar) (reduceScalar challenge)
  let sig := commitment ++ addScalar nonce product 0
  if verifyEd25519 publicKey message sig then some sig else none

/-! ### The masked ladder is `point_mul` -/

theorem toS_limbList (v : List Nat) : toS (limbList v) = toS v := by
  apply Fin.ext; rw [toS_val, toS_val, fv_limbs]

theorem chooseField_toS (l r : List Nat) (f : Nat) (hf : f ≤ 1) :
    toS (chooseField l r f) = if f = 1 then toS r else toS l := by
  unfold chooseField
  rw [swapFields_eq _ _ _ hf]
  by_cases e : f = 1
  · simp only [e, if_true, toS_limbList]
  · simp only [e, if_false, toS_limbList]

/-- **`choose_point` selects `right` for flag 1 and `left` for flag 0.** -/
theorem choosePoint_toP (l r : EdPoint) (f : Nat) (hf : f ≤ 1) :
    toP (choosePoint l r f) = if f = 1 then toP r else toP l := by
  unfold choosePoint toP
  simp only [chooseField_toS _ _ _ hf]
  by_cases e : f = 1
  · simp only [e, if_true]
  · simp only [e, if_false]

theorem foldl_secBit (td : List Nat) (h : toS td = Ed25519Spec.d + Ed25519Spec.d) :
    ∀ (xs : List Nat) (Q P : EdPoint) (s : Nat),
      toP2 ((xs.foldl (secBit td) (Q, P, s)).1, (xs.foldl (secBit td) (Q, P, s)).2.1) =
        runBits xs.length s (toP Q, toP P) := by
  intro xs
  induction xs with
  | nil => intro Q P s; rfl
  | cons x xs ih =>
    intro Q P s
    rw [List.foldl_cons, show secBit td (Q, P, s) x = (choosePoint Q (addPoints Q P td) (s &&& 1),
      addPoints P P td, s >>> 1) from rfl, ih, List.length_cons, runBits]
    have e1 : s >>> 1 = s / 2 := by rw [Nat.shiftRight_eq_div_pow]
    have e2 : (s &&& 1 = 1) ↔ s % 2 = 1 := by rw [Nat.and_one_is_mod]
    rw [e1, addPoints_eq _ _ _ h, choosePoint_toP _ _ _ (Nat.and_le_right)]
    by_cases odd : s % 2 = 1
    · rw [if_pos (e2.mpr odd), if_pos odd, addPoints_eq _ _ _ h]
    · rw [if_neg (fun c => odd (e2.mp c)), if_neg odd]

theorem secOctet_eq (td : List Nat) (h : toS td = Ed25519Spec.d + Ed25519Spec.d) (st : EdPoint × EdPoint)
    (octet : Nat) : toP2 (secOctet td st octet) = runBits 8 octet (toP2 st) := by
  unfold secOctet
  exact foldl_secBit td h _ _ _ _

theorem foldl_secOctet (td : List Nat) (h : toS td = Ed25519Spec.d + Ed25519Spec.d) :
    ∀ (bytes : List Nat) (st : EdPoint × EdPoint), (∀ b ∈ bytes, b < 256) →
      toP2 (bytes.foldl (secOctet td) st) = runBits (8 * bytes.length) (fromLE bytes) (toP2 st) := by
  intro bytes
  induction bytes with
  | nil => intro st _; rfl
  | cons b bs ih =>
    intro st hb
    have b256 := hb b (by simp)
    rw [List.foldl_cons, ih _ (fun x hx => hb x (List.mem_cons_of_mem _ hx)), secOctet_eq td h,
      List.length_cons, show 8 * (bs.length + 1) = 8 + 8 * bs.length by omega, runBits_add, Ed25519Spec.fromLE]
    congr 1
    · rw [show (2 : Nat) ^ 8 = 256 by rfl]; omega
    · rw [runBits_mod _ 8 (b + 256 * fromLE bs), show (2 : Nat) ^ 8 = 256 by rfl]
      congr 1; omega

/-- **The constant-time `multiply_secret` is RFC 8032 `point_mul` of the
little-endian scalar** (the same theorem as `multiplyPoint_eq` for the
variable-time loop). -/
theorem multiplySecret_eq (base : EdPoint) (scalar td : List Nat) (h : toS td = Ed25519Spec.d + Ed25519Spec.d)
    (hs : ∀ b ∈ scalar, b < 256) :
    toP (multiplySecret base scalar td) = pointMul (fromLE scalar) (toP base) := by
  have := foldl_secOctet td h scalar (identity, base) hs
  unfold multiplySecret
  rw [show toP (scalar.foldl (secOctet td) (identity, base)).1 =
    (toP2 (scalar.foldl (secOctet td) (identity, base))).1 from rfl, this, toP2]
  simp only
  rw [identity_eq, runBits_pointMul _ _ _ _ (fromLE_lt scalar hs)]
  rfl

/-! ### `encode_point` is `point_compress` -/

/-- RFC 8032 §5.1.2 (§6 `point_compress`): the 32 little-endian octets of
`y | ((x & 1) << 255)` for the affine `x = X / Z`, `y = Y / Z`; since
`y < p < 2^255` the `|` is `+`. -/
def compress (P : Point) : List Nat :=
  let zi := Ed25519Spec.inv P.z
  let x := P.x * zi
  let y := P.y * zi
  octets 32 (y.val + 2 ^ 255 * (x.val % 2))

theorem octets_take : ∀ (n x : Nat), (octets (n + 1) x).take n = octets n x := by
  intro n
  induction n with
  | zero => intro x; rfl
  | succ n ih => intro x; rw [octets, List.take_succ_cons, ih]; rfl

theorem octets_get : ∀ (n x k : Nat), k < n → (octets n x)[k]? = some (x / 256 ^ k % 256) := by
  intro n
  induction n with
  | zero => intro x k h; omega
  | succ n ih =>
    intro x k h
    cases k with
    | zero => simp [octets]
    | succ k =>
      rw [octets, List.getElem?_cons_succ, ih _ _ (by omega), Nat.div_div_eq_div_mul, Nat.pow_succ,
        Nat.mul_comm (256 ^ k) 256]

theorem or_high : ∀ a : Fin 128, a.val ||| 128 = a.val + 128 := by decide

theorem leNum_append (xs ys : List Nat) : leNum (xs ++ ys) = leNum xs + 2 ^ (8 * xs.length) * leNum ys := by
  rw [← fromLE_eq_leNum, ← fromLE_eq_leNum, ← fromLE_eq_leNum, fromLE_append]

/-- The octet layout of `encode_point`: the low 31 octets of `y`, then its
top octet with the sign bit. -/
theorem compress_octets (y b : Nat) (hy : y < 2 ^ 255) (hb : b ≤ 1) :
    (octets 32 y).take (32 - 1) ++ [octetAt (octets 32 y) 32 ||| (b <<< 7)] = octets 32 (y + 2 ^ 255 * b) := by
  have top : octetAt (octets 32 y) 32 = y / 2 ^ 248 := by
    unfold octetAt
    rw [octets_get 32 y 31 (by decide), show (256 : Nat) ^ 31 = 2 ^ 248 by rfl]
    simp only
    exact Nat.mod_eq_of_lt (by omega)
  have topLt : y / 2 ^ 248 < 128 := by omega
  have orEq : y / 2 ^ 248 ||| (b <<< 7) = y / 2 ^ 248 + 128 * b := by
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
    · simp
    · exact or_high ⟨_, topLt⟩
  rw [top, orEq, show 32 - 1 = 31 from rfl, octets_take]
  have lhsLen : (octets 31 y ++ [y / 2 ^ 248 + 128 * b]).length = 32 := by simp [octets_length]
  have lhsLt : ∀ x ∈ octets 31 y ++ [y / 2 ^ 248 + 128 * b], x < 256 := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact octets_lt 31 y x hx
    · simp at hx; omega
  rw [← octets_leNum _ lhsLt, lhsLen, leNum_append, leNum_octets, octets_length]
  congr 1
  simp only [leNum, Nat.mul_zero, Nat.add_zero]
  have := Nat.mod_add_div y (2 ^ 248)
  rw [show (256 : Nat) ^ 31 = 2 ^ 248 by rfl, show (2 : Nat) ^ 255 = 2 ^ 248 * 128 by rfl, Nat.mul_assoc,
    Nat.mul_add]
  omega

theorem p_le : Ed25519Spec.p ≤ 2 ^ 255 := by unfold Ed25519Spec.p; omega

theorem sf_lt (x : Ed25519Spec.F) : x.val < 2 ^ 255 := Nat.lt_of_lt_of_le x.isLt p_le

theorem encodeField_toS (v : List Nat) : encodeField v = octets 32 (toS v).val := by
  rw [encodeField_eq, toS_val]

theorem compress_core (X Y : Ed25519Spec.F) :
    (octets 32 Y.val).take (32 - 1) ++ [octetAt (octets 32 Y.val) 32 ||| ((octetAt (octets 32 X.val) 1 &&& 1) <<< 7)] =
      octets 32 (Y.val + 2 ^ 255 * (X.val % 2)) := by
  have low : (octetAt (octets 32 X.val) 1 &&& 1) = X.val % 2 := by
    unfold octetAt
    rw [octets_get 32 _ 0 (by decide)]
    simp only [Nat.pow_zero, Nat.div_one, Nat.and_one_is_mod]
    omega
  rw [low]
  exact compress_octets _ _ (sf_lt _) (by omega)

/-- **`encode_point` is RFC 8032 `point_compress`.** -/
theorem encodePoint_eq (q : EdPoint) : encodePoint q = compress (toP q) := by
  have hx : encodeField (fieldMultiply q.x (fieldInverse q.z)) =
      octets 32 (toS q.x * Ed25519Spec.inv (toS q.z)).val := by
    rw [encodeField_toS, toS_mul, toS_fieldInverse]
  have hy : encodeField (fieldMultiply q.y (fieldInverse q.z)) =
      octets 32 (toS q.y * Ed25519Spec.inv (toS q.z)).val := by
    rw [encodeField_toS, toS_mul, toS_fieldInverse]
  rw [show encodePoint q = (encodeField (fieldMultiply q.y (fieldInverse q.z))).take (32 - 1) ++
      [octetAt (encodeField (fieldMultiply q.y (fieldInverse q.z))) 32 |||
        ((octetAt (encodeField (fieldMultiply q.x (fieldInverse q.z))) 1 &&& 1) <<< 7)] from rfl,
    show compress (toP q) = octets 32 ((toS q.y * Ed25519Spec.inv (toS q.z)).val +
      2 ^ 255 * ((toS q.x * Ed25519Spec.inv (toS q.z)).val % 2)) from rfl, hx, hy]
  exact compress_core _ _

/-! ### Verify-after-sign -/

/-- **`ed25519_signature` returns only signatures that `verify_ed25519`
accepted, with the public key `ed25519_signing_public` derives.** -/
theorem signature_verified (seed message sig : List Nat) (h : signature seed message = some sig) :
    ∃ pk, signingPublic seed = some pk ∧ verifyEd25519 pk message sig = true := by
  unfold signature at h
  by_cases hl : seed.length ≠ 32 ∨ message.length > 2 ^ 32 - 64
  · rw [if_pos hl] at h; exact absurd h (by simp)
  · rw [ite_cond_eq_false _ _ (eq_false hl)] at h
    refine ⟨encodeMultiple (secretScalar (Sha512Impl.sha512Bytes seed)), ?_, ?_⟩
    · unfold signingPublic
      rw [ite_cond_eq_false _ _ (eq_false (fun e => hl (Or.inl e)))]
    · extract_lets at h
      split at h
      · rename_i hv; rw [← Option.some.inj h]; exact hv
      · exact absurd h (by simp)

/-! ### Scalar arithmetic modulo `L` -/

/-- `n` octets. -/
def Bytes (n : Nat) (l : List Nat) : Prop := l.length = n ∧ ∀ b ∈ l, b < 256

set_option maxRecDepth 100000 in
theorem xor255 : ∀ o : Fin 256, o.val ^^^ 255 = 255 - o.val := by decide

theorem and255 (x : Nat) : x &&& 255 = x % 256 := by
  rw [show (255 : Nat) = 2 ^ 8 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem and511 (x : Nat) : x &&& 511 = x % 512 := by
  rw [show (511 : Nat) = 2 ^ 9 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem shr8 (x : Nat) : x >>> 8 = x / 256 := by rw [Nat.shiftRight_eq_div_pow]

theorem xor1 {b : Nat} (h : b ≤ 1) : b ^^^ 1 = 1 - b := by
  rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;> rfl

theorem octetAt_succ (l : List Nat) (n : Nat) (h : n < l.length) : octetAt l (n + 1) = l[n] := by
  unfold octetAt; rw [Nat.add_sub_cancel, List.getElem?_eq_getElem h]

theorem octetAt_lt (l : List Nat) (hl : ∀ b ∈ l, b < 256) (i : Nat) : octetAt l i < 256 := by
  unfold octetAt
  split
  · rename_i o ho; exact hl o (List.mem_of_getElem? ho)
  · decide

theorem fromLE_single (x : Nat) : fromLE [x] = x := by simp [Ed25519Spec.fromLE]

theorem fromLE_take_succ (l : List Nat) (n : Nat) (h : n < l.length) :
    fromLE (l.take (n + 1)) = fromLE (l.take n) + 2 ^ (8 * n) * l[n] := by
  rw [List.take_succ, List.getElem?_eq_getElem h, Option.toList_some, fromLE_append, fromLE_single,
    List.length_take, Nat.min_eq_left (by omega)]

theorem addOctets_eq {a b c : Nat} (ha : a < 256) (hb : b < 256) (hc : c ≤ 1) : addOctets a b c = a + b + c := by
  unfold addOctets
  rw [and255, and255, Nat.and_one_is_mod, and511, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt (by omega : c < 2), Nat.mod_eq_of_lt (by omega)]

theorem range'_succ (n : Nat) : List.range' 1 (n + 1) = List.range' 1 n ++ [n + 1] := by
  rw [List.range'_concat]; simp; omega

/-- The invariant of `add_scalar`'s loop after `n` octets: the carry chain
of `left + right + c` and the borrow chain of `unreduced - L`. -/
theorem addSteps (l r : List Nat) (c : Nat) (hl : Bytes 32 l) (hr : Bytes 32 r) (hc : c ≤ 1) :
    ∀ n, n ≤ 32 → ∀ carry borrow U R,
      (List.range' 1 n).foldl (addStep l r) (c, 0, [], []) = (carry, borrow, U, R) →
      carry ≤ 1 ∧ borrow ≤ 1 ∧ Bytes n U ∧ Bytes n R ∧
      fromLE U + 2 ^ (8 * n) * carry = fromLE (l.take n) + fromLE (r.take n) + c ∧
      fromLE R + fromLE (order.take n) = fromLE U + 2 ^ (8 * n) * borrow := by
  intro n
  induction n with
  | zero =>
    intro _ carry borrow U R h
    simp only [List.range'_zero, List.foldl_nil, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    refine ⟨hc, by omega, ⟨rfl, by simp⟩, ⟨rfl, by simp⟩, ?_, ?_⟩ <;> simp [Ed25519Spec.fromLE]
  | succ n ih =>
    intro hn carry borrow U R h
    rw [range'_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at h
    generalize hst : (List.range' 1 n).foldl (addStep l r) (c, 0, [], []) = st at h
    obtain ⟨c0, b0, U0, R0⟩ := st
    obtain ⟨hc0, hb0, ⟨hU0l, hU0b⟩, ⟨hR0l, hR0b⟩, e1, e2⟩ := ih (by omega) c0 b0 U0 R0 hst
    have nl : n < l.length := by rw [hl.1]; omega
    have nr : n < r.length := by rw [hr.1]; omega
    have no : n < order.length := by simp [order]; omega
    have ha := hl.2 _ (List.getElem_mem nl)
    have hb := hr.2 _ (List.getElem_mem nr)
    have ho := (show ∀ x ∈ order, x < 256 by decide) _ (List.getElem_mem no)
    simp only [addStep, Prod.mk.injEq] at h
    obtain ⟨hcarry, hborrow, hU, hR⟩ := h
    simp only [octetAt_succ l n nl, octetAt_succ r n nr, octetAt_succ order n no, addOctets_eq ha hb hc0]
      at hcarry hborrow hU hR
    have hdig : (l[n] + r[n] + c0) &&& 255 < 256 := by rw [and255]; exact Nat.mod_lt _ (by decide)
    simp only [xor255 ⟨_, ho⟩, xor1 hb0, addOctets_eq hdig (by omega : 255 - order[n] < 256) (by omega : 1 - b0 ≤ 1)]
      at hborrow hR
    simp only [and255, shr8] at hcarry hborrow hU hR
    subst hcarry hborrow hU hR
    generalize hs : l[n] + r[n] + c0 = s
    generalize hd : s % 256 + (255 - order[n]) + (1 - b0) = d
    have sLt : s < 512 := by omega
    have dLt : d < 512 := by omega
    refine ⟨?_, ?_, ⟨by simp [hU0l], ?_⟩, ⟨by simp [hR0l], ?_⟩, ?_, ?_⟩
    · rw [Nat.and_one_is_mod]; exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    · rw [xor1 (Nat.and_le_right)]; omega
    · intro x hx; rcases List.mem_append.mp hx with hx | hx
      · exact hU0b x hx
      · simp at hx; omega
    · intro x hx; rcases List.mem_append.mp hx with hx | hx
      · exact hR0b x hx
      · simp at hx; omega
    · rw [fromLE_append, fromLE_single, hU0l, fromLE_take_succ l n nl, fromLE_take_succ r n nr,
        Nat.and_one_is_mod, Nat.mod_eq_of_lt (by omega : s / 256 < 2),
        show 8 * (n + 1) = 8 * n + 8 by omega, Nat.pow_add]
      have key : s % 256 + 256 * (s / 256) = l[n] + r[n] + c0 := by omega
      have h2 : 2 ^ (8 * n) * (s % 256) + 2 ^ (8 * n) * 2 ^ 8 * (s / 256) =
          2 ^ (8 * n) * l[n] + 2 ^ (8 * n) * r[n] + 2 ^ (8 * n) * c0 := by
        rw [Nat.mul_assoc, ← Nat.mul_add, show (2 : Nat) ^ 8 = 256 by rfl, key, Nat.mul_add, Nat.mul_add]
      omega
    · rw [fromLE_append, fromLE_single, hR0l, fromLE_append, fromLE_single, hU0l, fromLE_take_succ order n no,
        Nat.and_one_is_mod, Nat.mod_eq_of_lt (by omega : d / 256 < 2), xor1 (by omega : d / 256 ≤ 1),
        show 8 * (n + 1) = 8 * n + 8 by omega, Nat.pow_add]
      have key : d % 256 + order[n] + b0 = s % 256 + 256 * (1 - d / 256) := by omega
      have h2 : 2 ^ (8 * n) * (d % 256) + 2 ^ (8 * n) * order[n] + 2 ^ (8 * n) * b0 =
          2 ^ (8 * n) * (s % 256) + 2 ^ (8 * n) * 2 ^ 8 * (1 - d / 256) := by
        rw [Nat.mul_assoc, ← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add, show (2 : Nat) ^ 8 = 256 by rfl, key]
      omega

theorem foldl_snoc_map (f : Nat → Nat) : ∀ (xs acc : List Nat),
    xs.foldl (fun o i => o ++ [f i]) acc = acc ++ xs.map f := by
  intro xs
  induction xs with
  | nil => intro acc; simp
  | cons x xs ih => intro acc; rw [List.foldl_cons, ih]; simp

theorem map_octetAt (a : List Nat) : (List.range' 1 a.length).map (octetAt a) = a := by
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    rw [List.getElem_map, List.getElem_range', Nat.one_mul, Nat.add_comm, octetAt_succ a k h2]

theorem selectScalar_eq (a b : List Nat) (mask : Nat) :
    selectScalar a b mask = (List.range' 1 32).map (fun i => octetAt b i ^^^ ((octetAt a i ^^^ octetAt b i) &&& mask)) := by
  unfold selectScalar
  rw [foldl_snoc_map (fun i => octetAt b i ^^^ ((octetAt a i ^^^ octetAt b i) &&& mask))]
  simp

theorem select_full (a b : List Nat) (ha : Bytes 32 a) (hb : Bytes 32 b) : selectScalar a b 255 = a := by
  rw [selectScalar_eq]
  conv => rhs; rw [← map_octetAt a, ha.1]
  apply List.map_congr_left
  intro i _
  have x := octetAt_lt a ha.2 i
  have y := octetAt_lt b hb.2 i
  rw [and255, Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 8) x y), Nat.xor_comm (octetAt a i), ← Nat.xor_assoc,
    Nat.xor_self, Nat.zero_xor]

theorem select_zero (a b : List Nat) (hb : Bytes 32 b) : selectScalar a b 0 = b := by
  rw [selectScalar_eq]
  conv => rhs; rw [← map_octetAt b, hb.1]
  apply List.map_congr_left
  intro i _
  rw [Nat.and_zero, Nat.xor_zero]

theorem L_lt : 2 * L < 2 ^ 256 := by unfold Ed25519Spec.L; omega

theorem fromLE_lt32 (a : List Nat) (ha : Bytes 32 a) : fromLE a < 2 ^ 256 := by
  have := fromLE_lt a ha.2; rwa [ha.1] at this

/-- **`add_scalar` is `(left + right + c) mod L`** on canonical 32-octet scalars. -/
theorem addScalar_eq (l r : List Nat) (c : Nat) (hl : Bytes 32 l) (hr : Bytes 32 r) (hlL : fromLE l < L)
    (hrL : fromLE r < L) (hc : c ≤ 1) :
    Bytes 32 (addScalar l r c) ∧ fromLE (addScalar l r c) = (fromLE l + fromLE r + c) % L := by
  unfold addScalar
  generalize hst : (List.range' 1 32).foldl (addStep l r) (c, 0, [], []) = st
  obtain ⟨carry, borrow, U, R⟩ := st
  obtain ⟨hcar, hbor, hU, hR, e1, e2⟩ := addSteps l r c hl hr hc 32 (Nat.le_refl _) _ _ _ _ hst
  simp only
  have tl : l.take 32 = l := List.take_of_length_le (by have := hl.1; omega)
  have tr : r.take 32 = r := List.take_of_length_le (by have := hr.1; omega)
  have tOrd : order.take 32 = order := rfl
  rw [tl, tr] at e1
  rw [tOrd, fromLE_order] at e2
  have UT := fromLE_lt32 U hU
  have RT := fromLE_lt32 R hR
  have LT := L_lt
  rw [show 8 * 32 = 256 from rfl] at e1 e2
  generalize (2 : Nat) ^ 256 = T at *
  rcases (by omega : carry = 0 ∨ carry = 1) with rfl | rfl <;>
  rcases (by omega : borrow = 0 ∨ borrow = 1) with rfl | rfl <;> simp only [Nat.mul_zero, Nat.mul_one, Nat.add_zero] at e1 e2
  · -- borrow 0: the reduced value
    rw [select_zero _ _ hR]
    refine ⟨hR, ?_⟩
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [select_full _ _ hU hR]
    refine ⟨hU, ?_⟩
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · omega
  · omega

theorem mod_double (a b n : Nat) : (a % n + a % n + b) % n = (a + a + b) % n := by
  have h := Nat.mod_add_div a n
  have e : a + a + b = (a % n + a % n + b) + n * (2 * (a / n)) := by
    rw [Nat.mul_left_comm]; omega
  rw [e, Nat.add_mul_mod_self_left]

theorem mod_double' (a b n : Nat) : ((a % n + a % n) % n + b) % n = (a + a + b) % n := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, mod_double]

theorem mod_scale (a b c n : Nat) : (a % n * c + b) % n = (a * c + b) % n := by
  rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]

theorem zero_bytes : Bytes 32 zeroScalar := ⟨rfl, by decide⟩

theorem fromLE_zero : fromLE zeroScalar = 0 := by decide

theorem L_pos : 0 < L := by unfold Ed25519Spec.L; omega

theorem bit_split (o j : Nat) (hj : j < 8) :
    o / 2 ^ (7 - j) = 2 * (o / 2 ^ (8 - j)) + (o >>> (7 - j) &&& 1) := by
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow,
    show 8 - j = (7 - j) + 1 by omega, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
  omega

theorem flag_le (o k : Nat) : (o >>> k &&& 1) ≤ 1 := Nat.and_le_right

theorem reduceBits (o : Nat) (ho : o < 256) (x : List Nat) (hx : Bytes 32 x) (hxL : fromLE x < L) :
    ∀ j, j ≤ 8 → Bytes 32 ((List.range' 0 j).foldl (reduceBit o) x) ∧
      fromLE ((List.range' 0 j).foldl (reduceBit o) x) = (fromLE x * 2 ^ j + o / 2 ^ (8 - j)) % L := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨hx, ?_⟩
    simp only [List.range'_zero, List.foldl_nil, Nat.pow_zero, Nat.mul_one, Nat.sub_zero]
    rw [Nat.div_eq_of_lt (by omega), Nat.add_zero, Nat.mod_eq_of_lt hxL]
  | succ j ih =>
    intro hj
    obtain ⟨hb, hv⟩ := ih (by omega)
    rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.one_mul, Nat.zero_add]
    have vL : fromLE ((List.range' 0 j).foldl (reduceBit o) x) < L := by rw [hv]; exact Nat.mod_lt _ L_pos
    obtain ⟨hb', hv'⟩ := addScalar_eq _ _ _ hb hb vL vL (flag_le o (7 - j))
    refine ⟨hb', ?_⟩
    rw [show reduceBit o ((List.range' 0 j).foldl (reduceBit o) x) j = addScalar ((List.range' 0 j).foldl
      (reduceBit o) x) ((List.range' 0 j).foldl (reduceBit o) x) (o >>> (7 - j) &&& 1) from rfl,
      hv', hv, mod_double, show 8 - (j + 1) = 7 - j by omega, bit_split o j (by omega), Nat.pow_succ]
    apply congrArg (· % L)
    rw [← Nat.mul_assoc]
    omega

theorem reduceOctet_eq (bytes : List Nat) (hb : ∀ b ∈ bytes, b < 256) (x : List Nat) (hx : Bytes 32 x)
    (hxL : fromLE x < L) (k : Nat) (hk : k < bytes.length) :
    Bytes 32 (reduceOctet bytes x (k + 1)) ∧
      fromLE (reduceOctet bytes x (k + 1)) = (fromLE x * 256 + bytes[bytes.length - 1 - k]) % L := by
  unfold reduceOctet
  have e : octetAt bytes (bytes.length + 1 - (k + 1)) = bytes[bytes.length - 1 - k] := by
    rw [show bytes.length + 1 - (k + 1) = (bytes.length - 1 - k) + 1 by omega, octetAt_succ]
  rw [e]
  have := reduceBits _ (hb _ (List.getElem_mem (by omega : bytes.length - 1 - k < bytes.length))) x hx hxL 8 (Nat.le_refl _)
  rw [show (2 : Nat) ^ 8 = 256 from rfl, Nat.sub_self, Nat.pow_zero, Nat.div_one] at this
  exact this

theorem fromLE_drop (bytes : List Nat) (i : Nat) (h : i < bytes.length) :
    fromLE (bytes.drop i) = bytes[i] + 256 * fromLE (bytes.drop (i + 1)) := by
  rw [List.drop_eq_getElem_cons h, Ed25519Spec.fromLE]

/-- **`reduce_scalar` is the little-endian value modulo `L`**, as 32 octets. -/
theorem reduceScalar_eq (bytes : List Nat) (hb : ∀ b ∈ bytes, b < 256) :
    Bytes 32 (reduceScalar bytes) ∧ fromLE (reduceScalar bytes) = fromLE bytes % L := by
  have main : ∀ k, k ≤ bytes.length → Bytes 32 ((List.range' 1 k).foldl (reduceOctet bytes) zeroScalar) ∧
      fromLE ((List.range' 1 k).foldl (reduceOctet bytes) zeroScalar) = fromLE (bytes.drop (bytes.length - k)) % L := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨zero_bytes, ?_⟩
      simp only [List.range'_zero, List.foldl_nil, Nat.sub_zero, List.drop_length, fromLE_zero]
      rfl
    | succ k ih =>
      intro hk
      obtain ⟨hB, hV⟩ := ih (by omega)
      rw [range'_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have vL : fromLE ((List.range' 1 k).foldl (reduceOctet bytes) zeroScalar) < L := by
        rw [hV]; exact Nat.mod_lt _ L_pos
      obtain ⟨hB', hV'⟩ := reduceOctet_eq bytes hb _ hB vL k (by omega)
      refine ⟨hB', ?_⟩
      have hd : fromLE (bytes.drop (bytes.length - (k + 1))) =
          bytes[bytes.length - 1 - k] + 256 * fromLE (bytes.drop (bytes.length - k)) := by
        have := fromLE_drop bytes (bytes.length - 1 - k) (by omega)
        rw [show bytes.length - 1 - k + 1 = bytes.length - k by omega] at this
        rw [show bytes.length - (k + 1) = bytes.length - 1 - k by omega]
        exact this
      rw [hV', hV, mod_scale, hd]
      apply congrArg (· % L)
      omega
  have := main bytes.length (Nat.le_refl _)
  rw [Nat.sub_self, List.drop_zero] at this
  exact this

theorem select_flag (left : List Nat) (hl : Bytes 32 left) (f : Nat) (hf : f ≤ 1) :
    Bytes 32 (selectScalar left zeroScalar (255 * f)) ∧ fromLE (selectScalar left zeroScalar (255 * f)) = fromLE left * f := by
  rcases (by omega : f = 0 ∨ f = 1) with rfl | rfl
  · rw [Nat.mul_zero, select_zero _ _ zero_bytes, fromLE_zero, Nat.mul_zero]; exact ⟨zero_bytes, rfl⟩
  · rw [Nat.mul_one, select_full _ _ hl zero_bytes, Nat.mul_one]; exact ⟨hl, rfl⟩

theorem multiplyBits (left : List Nat) (hl : Bytes 32 left) (hlL : fromLE left < L) (o : Nat) (ho : o < 256)
    (x : List Nat)
    (hx : Bytes 32 x) (hxL : fromLE x < L) :
    ∀ j, j ≤ 8 → Bytes 32 ((List.range' 0 j).foldl (multiplyBit left o) x) ∧
      fromLE ((List.range' 0 j).foldl (multiplyBit left o) x) =
        (fromLE x * 2 ^ j + fromLE left * (o / 2 ^ (8 - j))) % L := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨hx, ?_⟩
    simp only [List.range'_zero, List.foldl_nil, Nat.pow_zero, Nat.mul_one, Nat.sub_zero]
    rw [Nat.div_eq_of_lt (by omega), Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt hxL]
  | succ j ih =>
    intro hj
    obtain ⟨hb, hv⟩ := ih (by omega)
    rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.one_mul, Nat.zero_add]
    generalize hacc : (List.range' 0 j).foldl (multiplyBit left o) x = acc at hb hv
    have vL : fromLE acc < L := by rw [hv]; exact Nat.mod_lt _ L_pos
    obtain ⟨hd, hdv⟩ := addScalar_eq acc acc 0 hb hb vL vL (by decide)
    obtain ⟨hs, hsv⟩ := select_flag left hl (o >>> (7 - j) &&& 1) (flag_le o (7 - j))
    have dL : fromLE (addScalar acc acc 0) < L := by rw [hdv]; exact Nat.mod_lt _ L_pos
    have sL : fromLE (selectScalar left zeroScalar (255 * (o >>> (7 - j) &&& 1))) < L := by
      rw [hsv]; rcases (by have := flag_le o (7 - j); omega : (o >>> (7 - j) &&& 1) = 0 ∨ (o >>> (7 - j) &&& 1) = 1)
        with h | h <;> rw [h] <;> simp [hlL, L_pos]
    obtain ⟨hr, hrv⟩ := addScalar_eq _ _ 0 hd hs dL sL (by decide)
    refine ⟨hr, ?_⟩
    rw [show multiplyBit left o acc j = addScalar (addScalar acc acc 0)
      (selectScalar left zeroScalar (255 * (o >>> (7 - j) &&& 1))) 0 from rfl, hrv, hdv, hsv, hv, Nat.add_zero,
      Nat.add_zero, mod_double', show 8 - (j + 1) = 7 - j by omega, bit_split o j (by omega), Nat.pow_succ]
    apply congrArg (· % L)
    rw [← Nat.mul_assoc, Nat.mul_add, Nat.mul_left_comm (fromLE left) 2]
    omega

theorem multiplyOctet_eq (left right : List Nat) (hl : Bytes 32 left) (hlL : fromLE left < L) (hr : Bytes 32 right)
    (x : List Nat) (hx : Bytes 32 x) (hxL : fromLE x < L) (k : Nat) (hk : k < 32) :
    Bytes 32 (multiplyOctet left right x (k + 1)) ∧
      fromLE (multiplyOctet left right x (k + 1)) = (fromLE x * 256 + fromLE left * right[31 - k]'(by rw [hr.1]; omega)) % L := by
  unfold multiplyOctet
  have e : octetAt right (32 + 1 - (k + 1)) = right[31 - k]'(by rw [hr.1]; omega) := by
    rw [show 32 + 1 - (k + 1) = (31 - k) + 1 by omega, octetAt_succ]
  rw [e]
  have := multiplyBits left hl hlL (right[31 - k]'(by rw [hr.1]; omega))
    (hr.2 _ (List.getElem_mem _)) x hx hxL 8 (Nat.le_refl _)
  rw [show (2 : Nat) ^ 8 = 256 from rfl, Nat.sub_self, Nat.pow_zero, Nat.div_one] at this
  exact this

/-- **`multiply_scalar` is `left * right mod L`** for a canonical `left`. -/
theorem multiplyScalar_eq (left right : List Nat) (hl : Bytes 32 left) (hlL : fromLE left < L) (hr : Bytes 32 right) :
    Bytes 32 (multiplyScalar left right) ∧ fromLE (multiplyScalar left right) = fromLE left * fromLE right % L := by
  have main : ∀ k, k ≤ 32 → Bytes 32 ((List.range' 1 k).foldl (multiplyOctet left right) zeroScalar) ∧
      fromLE ((List.range' 1 k).foldl (multiplyOctet left right) zeroScalar) =
        fromLE left * fromLE (right.drop (32 - k)) % L := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨zero_bytes, ?_⟩
      rw [List.range'_zero, List.foldl_nil, fromLE_zero, Nat.sub_zero, ← hr.1, List.drop_length]
      rfl
    | succ k ih =>
      intro hk
      obtain ⟨hB, hV⟩ := ih (by omega)
      rw [range'_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have vL : fromLE ((List.range' 1 k).foldl (multiplyOctet left right) zeroScalar) < L := by
        rw [hV]; exact Nat.mod_lt _ L_pos
      obtain ⟨hB', hV'⟩ := multiplyOctet_eq left right hl hlL hr _ hB vL k (by omega)
      refine ⟨hB', ?_⟩
      have hd : fromLE (right.drop (32 - (k + 1))) =
          right[31 - k]'(by rw [hr.1]; omega) + 256 * fromLE (right.drop (32 - k)) := by
        have := fromLE_drop right (31 - k) (by rw [hr.1]; omega)
        rw [show 31 - k + 1 = 32 - k by omega] at this
        rw [show 32 - (k + 1) = 31 - k by omega]
        exact this
      rw [hV', hV, mod_scale, hd]
      apply congrArg (· % L)
      rw [Nat.mul_add, Nat.mul_left_comm (fromLE left) 256]
      omega
  have := main 32 (Nat.le_refl _)
  rw [Nat.sub_self, List.drop_zero] at this
  exact this

/-- RFC 8032 §5.1.5 step 2: the low 32 octets of the hash, with the lowest
three bits of the first octet cleared, the highest bit of the last octet
cleared and its second highest bit set. -/
def prune (h : List Nat) : List Nat :=
  let b := h.take 32
  (b.set 0 (b.getD 0 0 &&& 248)).set 31 ((b.getD 31 0 &&& 127) ||| 64)

set_option maxRecDepth 100000 in
theorem clamp_top : ∀ x : Fin 256, (x.val &&& 63) ||| 64 = (x.val &&& 127) ||| 64 := by decide

/-- **`secret_scalar` is the pruning of RFC 8032 §5.1.5.** -/
theorem secretScalar_eq (h : List Nat) (hl : h.length = 64) (hb : ∀ b ∈ h, b < 256) :
    secretScalar h = prune h := by
  unfold secretScalar prune
  have t32 : (h.take 32).length = 32 := by simp [hl]
  apply List.ext_getElem
  · simp [hl]
  · intro i h1 h2
    simp only [List.length_set, t32] at h2
    have top : h[31] < 256 := hb _ (List.getElem_mem _)
    by_cases i0 : i = 0
    · subst i0; simp [octetAt, List.getElem?_eq_getElem (show 0 < h.length by omega)]
    by_cases i31 : i = 31
    · subst i31
      simp [octetAt, hl]
      exact clamp_top ⟨_, top⟩
    · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
      simp only [List.getElem_append, List.getElem_take, List.getElem_drop, List.length_take, List.length_cons,
        List.length_nil, hl]
      have a : i < 1 + 30 := by omega
      have b : ¬ i < 1 := by omega
      simp only [show min (32 - 1) (min 32 64) - (32 - 2) = 1 by rfl, show (0 : Nat) + 1 = 1 by rfl]
      have glen : ([octetAt (List.take 32 h) 1 &&& 248] ++ List.drop 1 (List.take (32 - 1) (List.take 32 h))).length
          = 31 := by simp [hl]
      rw [dif_pos (by rw [glen]; omega), dif_neg (by simp; omega)]
      congr 1
      omega

/-! ### RFC 8032 §5.1.5 and §5.1.6 -/

/-- RFC 8032 §5.1.5: the public key of the private key `seed`. `compress`
is the §5.1.2 encoding. -/
def rfcPublic (seed : List Nat) : List Nat :=
  compress (pointMul (fromLE (prune (Sha512Spec.sha512 seed))) Ed25519Spec.B)

/-- RFC 8032 §5.1.6: the signature of `M` under the private key `seed`. -/
def rfcSign (seed M : List Nat) : List Nat :=
  let h := Sha512Spec.sha512 seed
  let s := fromLE (prune h)
  let r := fromLE (Sha512Spec.sha512 (h.drop 32 ++ M)) % L
  let R := compress (pointMul r Ed25519Spec.B)
  let k := fromLE (Sha512Spec.sha512 (R ++ rfcPublic seed ++ M)) % L
  R ++ octets 32 ((r + k * s) % L)

theorem compress_bytes (P : Point) : Bytes 32 (compress P) := ⟨octets_length _ _, octets_lt _ _⟩

theorem prune_bytes (h : List Nat) (hb : ∀ b ∈ h, b < 256) : ∀ b ∈ prune h, b < 256 := by
  intro b hb'
  unfold prune at hb'
  rcases List.mem_or_eq_of_mem_set hb' with hb' | rfl
  · rcases List.mem_or_eq_of_mem_set hb' with hb' | rfl
    · exact hb b (List.mem_of_mem_take hb')
    · exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  · exact Nat.or_lt_two_pow (n := 8) (Nat.lt_of_le_of_lt Nat.and_le_right (by decide)) (by decide)

theorem bytes_octets (l : List Nat) (h : Bytes 32 l) : l = octets 32 (fromLE l) := by
  rw [fromLE_eq_leNum, ← h.1, octets_leNum l h.2]

theorem fromLE_octets32 (x : Nat) (hx : x < 2 ^ 256) : fromLE (octets 32 x) = x := by
  rw [fromLE_eq_leNum, leNum_octets, Nat.mod_eq_of_lt (by simpa using hx)]

theorem encodeMultiple_eq (scalar : List Nat) (hs : ∀ b ∈ scalar, b < 256) :
    encodeMultiple scalar = compress (pointMul (fromLE scalar) Ed25519Spec.B) := by
  obtain ⟨q, hq, hqB⟩ := decode_some basepoint (decodeFixed curveD) (decodeFixed sqrtMinusOne) (by decide)
    curveD_eq sqrtMinusOne_eq _ decompress_basepoint
  have td : toS (fieldAdd (decodeFixed curveD) (decodeFixed curveD)) = Ed25519Spec.d + Ed25519Spec.d := by
    rw [toS_add, curveD_eq]
  unfold encodeMultiple
  simp only [hq, Option.isSome_some, Bool.not_true, Bool.false_eq_true, if_false, Option.getD_some]
  rw [encodePoint_eq, multiplySecret_eq _ _ _ td hs, hqB]

/-- **`ed25519_signing_public` is RFC 8032 §5.1.5.** -/
theorem signingPublic_spec (seed : List Nat) (hs : Bytes 32 seed) : signingPublic seed = some (rfcPublic seed) := by
  unfold signingPublic
  rw [if_neg (by rw [hs.1]; decide), Sha512Impl.sha512Bytes_eq seed hs.2 (by rw [hs.1]; decide),
    secretScalar_eq _ (Sha512Spec.sha512_length _) (sha512_octets _),
    encodeMultiple_eq _ (prune_bytes _ (sha512_octets _))]
  rfl

theorem signingPublic_none (seed : List Nat) (h : seed.length ≠ 32) : signingPublic seed = none := by
  unfold signingPublic; rw [if_pos h]

theorem bytes_append {a b : List Nat} (ha : ∀ x ∈ a, x < 256) (hb : ∀ x ∈ b, x < 256) : ∀ x ∈ a ++ b, x < 256 := by
  intro x hx; rcases List.mem_append.mp hx with hx | hx
  · exact ha x hx
  · exact hb x hx

theorem mod_right (r a b n : Nat) : (r + a * (b % n)) % n = (r + a * b) % n := by
  conv => rhs; rw [← Nat.mod_add_div b n]
  rw [Nat.mul_add, ← Nat.add_assoc, Nat.mul_left_comm a n (b / n), Nat.add_mul_mod_self_left]

theorem mod_left (r a b n : Nat) : (r + a % n * b) % n = (r + a * b) % n := by
  conv => rhs; rw [← Nat.mod_add_div a n]
  rw [Nat.add_mul, ← Nat.add_assoc, Nat.mul_assoc n, Nat.add_mul_mod_self_left]

theorem L_lt_256 : L < 2 ^ 256 := by unfold Ed25519Spec.L; omega

/-- **`ed25519_signature` is RFC 8032 §5.1.6 followed by `verify_ed25519`**:
on a 32-octet key and a message of at most `MAX_LENGTH - 64` octets it
returns the RFC signature exactly when RFC 8032 §5.1.7 (cofactored)
accepts it and neither `A` nor `R` has small order. -/
theorem signature_spec (seed M : List Nat) (hs : Bytes 32 seed) (hM : ∀ b ∈ M, b < 256)
    (hl : M.length ≤ 2 ^ 32 - 64) :
    signature seed M =
      if Ed25519Spec.verify (rfcPublic seed) M (rfcSign seed M) && !smallOrder (rfcPublic seed) (rfcSign seed M)
      then some (rfcSign seed M) else none := by
  have hlen : ¬ (seed.length ≠ 32 ∨ M.length > 2 ^ 32 - 64) := by rw [hs.1]; omega
  unfold signature
  rw [if_neg hlen]
  -- the expanded key
  have hE : Sha512Impl.sha512Bytes seed = Sha512Spec.sha512 seed :=
    Sha512Impl.sha512Bytes_eq seed hs.2 (by rw [hs.1]; decide)
  have hHb := sha512_octets seed
  have hHl := Sha512Spec.sha512_length seed
  generalize hh : Sha512Spec.sha512 seed = h at hE hHb hHl
  have hScalar : secretScalar h = prune h := secretScalar_eq h hHl hHb
  have hPb := prune_bytes h hHb
  have hA : encodeMultiple (prune h) = rfcPublic seed := by
    rw [encodeMultiple_eq _ hPb]; unfold rfcPublic; rw [hh]
  have hPfx : h.drop (h.length - 32) = h.drop 32 := by rw [hHl]
  -- the nonce
  have hDb : ∀ b ∈ h.drop 32 ++ M, b < 256 := bytes_append (fun x hx => hHb x (List.mem_of_mem_drop hx)) hM
  have hDl : (h.drop 32 ++ M).length * 8 < 2 ^ 64 := by simp [hHl]; omega
  have hN := Sha512Impl.sha512Bytes_eq _ hDb hDl
  obtain ⟨nB, nV⟩ := reduceScalar_eq (Sha512Spec.sha512 (h.drop 32 ++ M)) (sha512_octets _)
  generalize hr : fromLE (Sha512Spec.sha512 (h.drop 32 ++ M)) % L = r at nV
  have rL : r < L := by rw [← hr]; exact Nat.mod_lt _ L_pos
  have hNo : reduceScalar (Sha512Spec.sha512 (h.drop 32 ++ M)) = octets 32 r := by
    rw [bytes_octets _ nB, nV]
  have hR : encodeMultiple (octets 32 r) = compress (pointMul r Ed25519Spec.B) := by
    rw [encodeMultiple_eq _ (octets_lt _ _), fromLE_octets32 r (by have := L_lt_256; omega)]
  -- the challenge
  have hCb : ∀ b ∈ compress (pointMul r Ed25519Spec.B) ++ rfcPublic seed ++ M, b < 256 :=
    bytes_append (bytes_append (compress_bytes _).2 (compress_bytes _).2) hM
  have hCl : (compress (pointMul r Ed25519Spec.B) ++ rfcPublic seed ++ M).length * 8 < 2 ^ 64 := by
    simp [(compress_bytes _).1, rfcPublic]; omega
  have hC := Sha512Impl.sha512Bytes_eq _ hCb hCl
  -- the product and the sum
  obtain ⟨sB, sV⟩ := reduceScalar_eq (prune h) hPb
  obtain ⟨kB, kV⟩ := reduceScalar_eq (Sha512Spec.sha512 (compress (pointMul r Ed25519Spec.B) ++ rfcPublic seed ++ M))
    (sha512_octets _)
  have sL : fromLE (reduceScalar (prune h)) < L := by rw [sV]; exact Nat.mod_lt _ L_pos
  obtain ⟨pB, pV⟩ := multiplyScalar_eq _ _ sB sL kB
  have pL : fromLE (multiplyScalar (reduceScalar (prune h)) (reduceScalar
      (Sha512Spec.sha512 (compress (pointMul r Ed25519Spec.B) ++ rfcPublic seed ++ M)))) < L := by
    rw [pV]; exact Nat.mod_lt _ L_pos
  have rL' : fromLE (octets 32 r) < L := by rw [fromLE_octets32 r (by have := L_lt_256; omega)]; exact rL
  obtain ⟨aB, aV⟩ := addScalar_eq (octets 32 r) _ 0 ⟨octets_length _ _, octets_lt _ _⟩ pB rL' pL (by decide)
  have hS : addScalar (octets 32 r) (multiplyScalar (reduceScalar (prune h)) (reduceScalar
      (Sha512Spec.sha512 (compress (pointMul r Ed25519Spec.B) ++ rfcPublic seed ++ M)))) 0 =
      octets 32 ((r + fromLE (Sha512Spec.sha512 (compress (pointMul r Ed25519Spec.B) ++ rfcPublic seed ++ M)) % L *
        fromLE (prune h)) % L) := by
    rw [bytes_octets _ aB, aV, pV, sV, kV, fromLE_octets32 r (by have := L_lt_256; omega), Nat.add_zero]
    apply congrArg (octets 32)
    generalize fromLE (prune h) = A
    generalize fromLE (Sha512Spec.sha512 (compress (pointMul r Ed25519Spec.B) ++ rfcPublic seed ++ M)) = K
    rw [Nat.add_mod_mod, mod_right, mod_left, mod_left, Nat.mul_comm A K]
  have hSig : rfcSign seed M = compress (pointMul r Ed25519Spec.B) ++ octets 32 ((r + fromLE (Sha512Spec.sha512
      (compress (pointMul r Ed25519Spec.B) ++ rfcPublic seed ++ M)) % L * fromLE (prune h)) % L) := by
    simp only [rfcSign, hh, hr]
  have hSigB : ∀ b ∈ rfcSign seed M, b < 256 := by
    rw [hSig]; exact bytes_append (compress_bytes _).2 (octets_lt _ _)
  have hV := verifyEd25519_rfc (rfcPublic seed) M (rfcSign seed M) (compress_bytes _).2 hM hSigB
  have hML : decide (M.length ≤ maxLength - 64) = true := by unfold maxLength; simpa using hl
  rw [hML, Bool.and_true] at hV
  simp only [hE, hScalar, hA, hPfx, hN, hNo, hR, hC, hS, ← hSig, hV]

/-- **A returned signature is RFC 8032 §5.1.6 `sign` and passes §5.1.7.** -/
theorem signature_rfc (seed M sig : List Nat) (hs : Bytes 32 seed) (hM : ∀ b ∈ M, b < 256)
    (hl : M.length ≤ 2 ^ 32 - 64) (h : signature seed M = some sig) :
    sig = rfcSign seed M ∧ Ed25519Spec.verify (rfcPublic seed) M sig = true := by
  rw [signature_spec seed M hs hM hl] at h
  split at h
  · rename_i hv
    have e := Option.some.inj h
    subst e
    exact ⟨rfl, (Bool.and_eq_true _ _).mp hv |>.1⟩
  · exact absurd h (by simp)

/-- A key that is not 32 octets or a message over `MAX_LENGTH - 64` octets
is refused. -/
theorem signature_none (seed M : List Nat) (h : seed.length ≠ 32 ∨ M.length > 2 ^ 32 - 64) :
    signature seed M = none := by
  unfold signature; rw [if_pos h]

end NetCrypto.Ed25519Sign
