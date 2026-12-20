import NetCrypto.Field25519Impl
import NetCrypto.X25519Spec

/-!
# Brava X25519 (`standard_source/Curve25519`, `standard_source/NetX25519`), the model

Each definition transcribes one Brava function (or loop body);
`tools/check_x25519.py` proves each equal to the translation of the source
text (`X25519Source.lean`). A field value is its list of limbs
(`Field25519Impl`), a `LadderPoint` the two lists `x`, `z`.

Main theorems:

* `scalarBit_eq`: `scalar_bit(k, t)` is bit `t` of `decodeScalar25519(k)`
  for every 32-octet `k` and `t ≤ 254`;
* `ladderIter_eq`, `ladder_fold`: the Brava ladder state, read in `GF(p)`, is the RFC state
  after every iteration;
* `x25519_eq`: for 32-octet `secret` and `peer`, `Curve25519.x25519` is
  RFC 7748 `X25519(k, u)`; `x25519Public_eq` likewise with `u = 9`;
* `netX25519Public_eq`, `x25519Agree_eq`: the NetX25519 wrappers return
  `NONE` exactly when an input is not 32 octets or (for `x25519_agree`)
  the RFC output is all zero, and the RFC output otherwise.
-/
namespace NetCrypto.X25519Impl
open NetCrypto.Field25519Impl

/-! ### The model -/

/-- `BASE_POINT`. -/
def basePoint : List Nat :=
  [9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- `LADDER_A24`. -/
def ladderA24 : List Nat :=
  [0x41, 0xDB, 0x01, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- `LadderPoint`. -/
structure LadderPoint where
  x : List Nat
  z : List Nat

/-- `scalar_bit`. -/
def scalarBit (scalar : List Nat) (position : Nat) : Nat :=
  if position < 3 then 0 else
  if position = 255 - 1 then 1 else
  let index := (position >>> 3) + 1
  let bit := position &&& 7
  (scalar.getD (index - 1) 0 >>> bit) &&& 1

/-- `swap_points`. -/
def swapPoints (left right : LadderPoint) (flag : Nat) : LadderPoint × LadderPoint :=
  let xs := swapFields left.x right.x flag
  let zs := swapFields left.z right.z flag
  (⟨xs.1, zs.1⟩, ⟨xs.2, zs.2⟩)

/-- `ladder_step`. -/
def ladderStep (left right : LadderPoint) (reference factor : List Nat) : LadderPoint × LadderPoint :=
  let sumLeft := fieldAdd left.x left.z
  let sumSquared := fieldSquare sumLeft
  let differenceLeft := fieldSubtract left.x left.z
  let differenceSquared := fieldSquare differenceLeft
  let gap := fieldSubtract sumSquared differenceSquared
  let sumRight := fieldAdd right.x right.z
  let differenceRight := fieldSubtract right.x right.z
  let diagonal := fieldMultiply differenceRight sumLeft
  let opposite := fieldMultiply sumRight differenceLeft
  let firstX := fieldMultiply sumSquared differenceSquared
  let firstZ := fieldMultiply gap (fieldAdd sumSquared (fieldMultiply factor gap))
  let secondX := fieldSquare (fieldAdd diagonal opposite)
  let secondZ := fieldMultiply reference (fieldSquare (fieldSubtract diagonal opposite))
  (⟨firstX, firstZ⟩, ⟨secondX, secondZ⟩)

/-- One iteration of the loop of `x25519`: state `(left, right, swap)`. -/
def ladderIter (secret initial factor : List Nat) (st : LadderPoint × LadderPoint × Nat) (i : Nat) :
    LadderPoint × LadderPoint × Nat :=
  let position := 255 - 1 - i
  let active := scalarBit secret position
  let swapped := swapPoints st.1 st.2.1 (active ^^^ st.2.2)
  let stepped := ladderStep swapped.1 swapped.2 initial factor
  (stepped.1, stepped.2, active)

/-- `Curve25519.x25519`. -/
def x25519 (secret peer : List Nat) : List Nat :=
  let initial := decodeFixed peer
  let factor := decodeFixed ladderA24
  let st := (List.range' 0 255).foldl (ladderIter secret initial factor)
    (⟨fieldConstant 1, fieldConstant 0⟩, ⟨initial, fieldConstant 1⟩, 0)
  let final := swapPoints st.1 st.2.1 st.2.2
  encodeField (fieldMultiply final.1.x (fieldInverse final.1.z))

/-- `Curve25519.x25519_public`. -/
def x25519Public (secret : List Nat) : List Nat := x25519 secret basePoint

/-- `NetX25519.x25519_public`. -/
def netX25519Public (secret : List Nat) : Option (List Nat) :=
  if secret.length ≠ 32 then none else some (x25519Public secret)

/-- `NetX25519.x25519_agree`. -/
def x25519Agree (secret peer : List Nat) : Option (List Nat) :=
  if secret.length ≠ 32 ∨ peer.length ≠ 32 then none else
  let shared := x25519 secret peer
  let combined := shared.foldl (fun combined octet => combined ||| octet) 0
  if combined = 0 then none else some shared

/-! ### Field values as elements of `GF(p)` -/

/-- `GF(p)` of the specification. -/
abbrev SF := X25519Spec.F

theorem p_eq : X25519Spec.p = NetCrypto.Field25519.prime := rfl

/-- The element of `GF(p)` a list of limbs stands for. -/
def toS (v : List Nat) : SF := ⟨fv v % NetCrypto.Field25519.prime, Nat.mod_lt _ (by decide)⟩

theorem toS_val (v : List Nat) : (toS v).val = fv v % NetCrypto.Field25519.prime := rfl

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

theorem toS_limbs (v : List Nat) : toS (limbList v) = toS v := by
  apply Fin.ext; rw [toS_val, toS_val, fv_limbs]

/-- `field_inverse` is the power `z^(p - 2)` of RFC 7748. -/
theorem toS_fieldInverse (v : List Nat) : toS (fieldInverse v) = X25519Spec.fpow (toS v) (X25519Spec.p - 2) := by
  rw [X25519Spec.fpow_eq]
  exact Fin.ext (congrArg Fin.val (toF_fieldInverse v))

/-! ### One ladder iteration -/

/-- The RFC state a Brava loop state stands for. -/
def toState (st : LadderPoint × LadderPoint × Nat) : X25519Spec.State :=
  ⟨toS st.1.x, toS st.1.z, toS st.2.1.x, toS st.2.1.z, st.2.2⟩

theorem swapPoints_eq (l r : LadderPoint) (flag : Nat) (hf : flag ≤ 1) :
    swapPoints l r flag = if flag = 1 then (⟨limbList r.x, limbList r.z⟩, ⟨limbList l.x, limbList l.z⟩)
      else (⟨limbList l.x, limbList l.z⟩, ⟨limbList r.x, limbList r.z⟩) := by
  unfold swapPoints
  rw [swapFields_eq _ _ _ hf, swapFields_eq _ _ _ hf]
  by_cases h : flag = 1
  · simp only [if_pos h]
  · simp only [if_neg h]

theorem xor_le_one {a b : Nat} (ha : a ≤ 1) (hb : b ≤ 1) : a ^^^ b ≤ 1 := by
  rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;> rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;> decide

theorem scalarBit_le (k : List Nat) (t : Nat) : scalarBit k t ≤ 1 := by
  unfold scalarBit
  split
  · omega
  · split
    · omega
    · simp only
      exact Nat.le_of_lt_succ (Nat.and_lt_two_pow _ (n := 1) (by decide))

/-- One Brava loop iteration is one RFC iteration, for bit `254 - i`. -/
theorem ladderIter_eq (secret initial factor : List Nat) (k : Nat) (x1 : SF)
    (hx : toS initial = x1) (ha : toS factor = X25519Spec.a24)
    (st : LadderPoint × LadderPoint × Nat) (hs : st.2.2 ≤ 1) (i : Nat)
    (hb : scalarBit secret (255 - 1 - i) = (k >>> (255 - 1 - i)) &&& 1) :
    toState (ladderIter secret initial factor st i) = X25519Spec.ladderStep k x1 (toState st) (255 - 1 - i) := by
  obtain ⟨⟨lx, lz⟩, ⟨rx, rz⟩, sw⟩ := st
  simp only at hs
  unfold ladderIter X25519Spec.ladderStep toState
  simp only
  rw [← hb, swapPoints_eq _ _ _ (xor_le_one (scalarBit_le _ _) hs), Nat.xor_comm]
  unfold X25519Spec.cswap
  by_cases h : sw ^^^ scalarBit secret (255 - 1 - i) = 1
  · simp only [if_pos h, ladderStep, toS_add, toS_sub, toS_mul, toS_square, toS_limbs, hx, ha]
  · simp only [if_neg h, ladderStep, toS_add, toS_sub, toS_mul, toS_square, toS_limbs, hx, ha]

theorem ladder_fold (secret initial factor : List Nat) (k : Nat) (x1 : SF)
    (hx : toS initial = x1) (ha : toS factor = X25519Spec.a24)
    (hb : ∀ t, t ≤ 254 → scalarBit secret t = (k >>> t) &&& 1) :
    ∀ (is : List Nat) (st : LadderPoint × LadderPoint × Nat), st.2.2 ≤ 1 → (∀ i ∈ is, i < 255) →
      toState (is.foldl (ladderIter secret initial factor) st) =
        (is.map (fun i => 255 - 1 - i)).foldl (X25519Spec.ladderStep k x1) (toState st) ∧
      (is.foldl (ladderIter secret initial factor) st).2.2 ≤ 1 := by
  intro is
  induction is with
  | nil => intro st hs _; exact ⟨rfl, hs⟩
  | cons i is ih =>
    intro st hs hi
    have hi0 : i < 255 := hi i (by simp)
    have step := ladderIter_eq secret initial factor k x1 hx ha st hs i (hb _ (by omega))
    have sw : (ladderIter secret initial factor st i).2.2 ≤ 1 := scalarBit_le _ _
    obtain ⟨e, b⟩ := ih (ladderIter secret initial factor st i) sw (fun j hj => hi j (List.mem_cons_of_mem _ hj))
    refine ⟨?_, by rw [List.foldl_cons]; exact b⟩
    rw [List.foldl_cons, e, step, List.map_cons, List.foldl_cons]

theorem ladderBits_eq : (List.range' 0 255).map (fun i => 255 - 1 - i) = X25519Spec.ladderBits := by
  unfold X25519Spec.ladderBits
  rw [List.range_eq_range', List.reverse_range', ← List.range_eq_range']
  rfl

theorem final_eq (st : LadderPoint × LadderPoint × Nat) (hs : st.2.2 ≤ 1) :
    toS (fieldMultiply (swapPoints st.1 st.2.1 st.2.2).1.x (fieldInverse (swapPoints st.1 st.2.1 st.2.2).1.z)) =
      (X25519Spec.cswap (toState st).swap (toState st).x2 (toState st).x3).1 *
        X25519Spec.fpow (X25519Spec.cswap (toState st).swap (toState st).z2 (toState st).z3).1 (X25519Spec.p - 2) := by
  rw [swapPoints_eq _ _ _ hs]
  unfold X25519Spec.cswap toState
  by_cases h : st.2.2 = 1
  · simp only [if_pos h, toS_mul, toS_fieldInverse, toS_limbs]
  · simp only [if_neg h, toS_mul, toS_fieldInverse, toS_limbs]

/-! ### Octet strings -/

theorem leNum_append (a b : List Nat) : leNum (a ++ b) = leNum a + 256 ^ a.length * leNum b := by
  induction a with
  | nil => simp [leNum]
  | cons x a ih =>
    simp only [List.cons_append, leNum, ih, List.length_cons, Nat.pow_succ]
    rw [Nat.mul_add, Nat.add_assoc, ← Nat.mul_assoc, Nat.mul_comm 256 (256 ^ a.length)]

theorem decodeLE_take (l : List Nat) : ∀ n,
    ((List.range n).map (fun i => l.getD i 0 <<< (8 * i))).sum = leNum (l.take n) := by
  intro n
  induction n with
  | zero => simp [leNum]
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, List.take_add_one, leNum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    congr 1
    by_cases h : n < l.length
    · rw [List.getElem?_eq_getElem h, List.length_take, Nat.min_eq_left (by omega), getD_lt 0 h]
      simp only [Option.toList_some, leNum, Nat.mul_zero, Nat.add_zero, WordLemmas.shl_eq_mul, Nat.pow_mul]
      rw [Nat.mul_comm]
    · simp [List.getElem?_eq_none (show l.length ≤ n by omega), leNum]

theorem decodeLE_eq (l : List Nat) (hl : l.length = 32) : X25519Spec.decodeLittleEndian l = leNum l := by
  unfold X25519Spec.decodeLittleEndian
  rw [show (X25519Spec.bits + 7) / 8 = 32 from rfl, decodeLE_take, List.take_of_length_le (by omega)]

theorem octets_getD {l : List Nat} (h : ∀ b ∈ l, b < 256) (j : Nat) : l.getD j 0 < 256 := by
  by_cases hj : j < l.length
  · rw [getD_lt 0 hj]; exact h _ (List.getElem_mem hj)
  · rw [getD_ge 0 (by omega)]; decide

theorem testLE (l : List Nat) (hl : ∀ j, l.getD j 0 < 256) :
    ∀ t, (leNum l >>> t) &&& 1 = (l.getD (t / 8) 0 >>> (t % 8)) &&& 1 := by
  induction l with
  | nil => intro t; simp [leNum]
  | cons b bs ih =>
    intro t
    have hb : b < 256 := hl 0
    have hbs : ∀ j, bs.getD j 0 < 256 := fun j => hl (j + 1)
    simp only [Nat.and_one_is_mod, WordLemmas.shr_eq_div, leNum]
    by_cases t8 : t < 8
    · rw [show t / 8 = 0 by omega, show t % 8 = t by omega, List.getD_cons_zero]
      rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Nat.reducePow] <;> omega
    · have e : 2 ^ t = 256 * 2 ^ (t - 8) := by
        rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_add]; congr 1; omega
      rw [e, ← Nat.div_div_eq_div_mul, show (b + 256 * leNum bs) / 256 = leNum bs by omega,
        show t / 8 = (t - 8) / 8 + 1 by omega, show t % 8 = (t - 8) % 8 by omega, List.getD_cons_succ]
      have := ih hbs (t - 8)
      simp only [Nat.and_one_is_mod, WordLemmas.shr_eq_div] at this
      exact this

/-! ### Clamping and `scalar_bit` -/

/-- The octets of `decodeScalar25519 k`. -/
theorem clamp_getD (k : List Nat) (hl : k.length = 32) (j : Nat) :
    (((k.set 0 (k.getD 0 0 &&& 248)).set 31 ((k.set 0 (k.getD 0 0 &&& 248)).getD 31 0 &&& 127)).set 31
      (((k.set 0 (k.getD 0 0 &&& 248)).set 31 ((k.set 0 (k.getD 0 0 &&& 248)).getD 31 0 &&& 127)).getD 31 0 ||| 64)).getD j 0 =
      if j = 0 then k.getD 0 0 &&& 248 else if j = 31 then (k.getD 31 0 &&& 127) ||| 64 else k.getD j 0 := by
  generalize k.getD 0 0 &&& 248 = a
  have l1 : (k.set 0 a).length = 32 := by rw [List.length_set, hl]
  have e1 : ∀ j, (k.set 0 a).getD j 0 = if 0 = j then a else k.getD j 0 := fun j => getD_set k 0 j a (by omega)
  have e2 : ∀ j b, ((k.set 0 a).set 31 b).getD j 0 = if 31 = j then b else (k.set 0 a).getD j 0 :=
    fun j b => getD_set _ 31 j b (by omega)
  have e3 : ∀ j b c, (((k.set 0 a).set 31 b).set 31 c).getD j 0 =
      if 31 = j then c else ((k.set 0 a).set 31 b).getD j 0 :=
    fun j b c => getD_set _ 31 j c (by rw [List.length_set]; omega)
  simp only [e1, e2, e3]
  by_cases j0 : j = 0
  · subst j0; simp
  · by_cases j31 : j = 31
    · subst j31; simp
    · simp [j0, j31, Ne.symm j0, Ne.symm j31]

theorem clamp_low : ∀ x, x < 256 → ∀ s, s < 3 → ((x &&& 248) >>> s) &&& 1 = 0 := by decide +kernel
theorem clamp_low_keep : ∀ x, x < 256 → ∀ s, s < 8 → 3 ≤ s → ((x &&& 248) >>> s) &&& 1 = (x >>> s) &&& 1 := by
  decide +kernel
theorem clamp_high : ∀ x, x < 256 → (((x &&& 127) ||| 64) >>> 6) &&& 1 = 1 := by decide +kernel
theorem clamp_high_keep : ∀ x, x < 256 → ∀ s, s < 6 → (((x &&& 127) ||| 64) >>> s) &&& 1 = (x >>> s) &&& 1 := by
  decide +kernel
theorem clamp_lt : ∀ x, x < 256 → x &&& 248 < 256 ∧ (x &&& 127) ||| 64 < 256 := by decide +kernel

/-- **`scalar_bit(k, t)` is bit `t` of the clamped scalar** `decodeScalar25519(k)`. -/
theorem scalarBit_eq (k : List Nat) (hl : k.length = 32) (hk : ∀ b ∈ k, b < 256) (t : Nat) (ht : t ≤ 254) :
    scalarBit k t = (X25519Spec.decodeScalar25519 k >>> t) &&& 1 := by
  have ho := octets_getD hk
  unfold X25519Spec.decodeScalar25519
  simp only
  have l3 : (((k.set 0 (k.getD 0 0 &&& 248)).set 31 ((k.set 0 (k.getD 0 0 &&& 248)).getD 31 0 &&& 127)).set 31
      (((k.set 0 (k.getD 0 0 &&& 248)).set 31 ((k.set 0 (k.getD 0 0 &&& 248)).getD 31 0 &&& 127)).getD 31 0 ||| 64)).length = 32 := by
    simp only [List.length_set, hl]
  rw [decodeLE_eq _ l3, testLE _ (fun j => by
    rw [clamp_getD k hl j]
    have := clamp_lt (k.getD 0 0) (ho 0)
    have := clamp_lt (k.getD 31 0) (ho 31)
    split
    · omega
    · split
      · omega
      · exact ho j), clamp_getD k hl]
  unfold scalarBit
  rw [WordLemmas.shr_eq_div, show (7 : Nat) = 2 ^ 3 - 1 from rfl, WordLemmas.mask_eq_mod]
  by_cases t3 : t < 3
  · rw [if_pos t3, if_pos (by omega : t / 8 = 0), show t % 8 = t by omega, clamp_low _ (ho 0) t t3]
  · rw [if_neg t3]
    by_cases t254 : t = 255 - 1
    · rw [if_pos t254, t254, if_neg (by decide), if_pos (by decide)]
      exact (clamp_high _ (ho 31)).symm
    · rw [if_neg t254]
      simp only [show t / 2 ^ 3 + 1 - 1 = t / 8 by omega, show t % 2 ^ 3 = t % 8 by rfl]
      by_cases j0 : t / 8 = 0
      · rw [if_pos j0, j0, clamp_low_keep _ (ho 0) _ (by omega) (by omega)]
      · rw [if_neg j0]
        by_cases j31 : t / 8 = 31
        · rw [if_pos j31, j31, clamp_high_keep _ (ho 31) _ (by omega)]
        · rw [if_neg j31]

/-! ### Decoding `u` and the constants -/

theorem decodeU_eq (u : List Nat) (hl : u.length = 32) (hu : ∀ b ∈ u, b < 256) :
    X25519Spec.decodeUCoordinate u = leNum u % 2 ^ 255 := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, rfl⟩ := list32 u hl
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hu
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31⟩ := hu
  clear hl
  unfold X25519Spec.decodeUCoordinate
  rw [decodeLE_eq _ (by simp)]
  rw [show (1 <<< (X25519Spec.bits % 8)) - 1 = 2 ^ 7 - 1 from rfl, WordLemmas.mask_eq_mod]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.add_one_sub_one, List.set_cons_succ,
    List.set_cons_zero, List.getD_cons_succ, List.getD_cons_zero, leNum, Nat.reducePow]
  omega

theorem toS_decodeFixed (u : List Nat) (hl : u.length = 32) (hu : ∀ b ∈ u, b < 256) :
    toS (decodeFixed u) = Fin.ofNat X25519Spec.p (X25519Spec.decodeUCoordinate u) := by
  apply Fin.ext
  rw [toS_val, fv_decodeFixed u hl hu, decodeU_eq u hl hu, Fin.val_ofNat]
  rfl

theorem toS_a24 : toS (decodeFixed ladderA24) = X25519Spec.a24 := by
  apply Fin.ext
  rw [toS_val, fv_decodeFixed _ (by decide) (by decide)]
  decide

/-! ### Encoding -/

theorem octets_map (m : Nat) : ∀ x, (List.range m).map (fun i => (x >>> (8 * i)) &&& 255) = octets m x := by
  induction m with
  | zero => intro x; rfl
  | succ m ih =>
    intro x
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, octets, ← ih (x / 256)]
    congr 1
    · rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, WordLemmas.mask_eq_mod]; simp
    · apply List.map_congr_left
      intro i _
      simp only [Function.comp_def, Nat.succ_eq_add_one]
      rw [show 8 * (i + 1) = 8 + 8 * i by omega, Nat.shiftRight_add, WordLemmas.shr_eq_div x 8]

theorem encodeU_eq (n : Nat) : X25519Spec.encodeUCoordinate n = octets 32 (n % X25519Spec.p) := by
  unfold X25519Spec.encodeUCoordinate
  rw [show (X25519Spec.bits + 7) / 8 = 32 from rfl]
  exact octets_map 32 _

/-! ### `x25519` -/

/-- **`Curve25519.x25519` is RFC 7748 `X25519`** for every 32-octet secret and peer value. -/
theorem x25519_eq (secret peer : List Nat) (hsl : secret.length = 32) (hso : ∀ b ∈ secret, b < 256)
    (hpl : peer.length = 32) (hpo : ∀ b ∈ peer, b < 256) :
    x25519 secret peer = X25519Spec.x25519 secret peer := by
  have hx := toS_decodeFixed peer hpl hpo
  have hb : ∀ t, t ≤ 254 → scalarBit secret t = (X25519Spec.decodeScalar25519 secret >>> t) &&& 1 :=
    fun t ht => scalarBit_eq secret hsl hso t ht
  obtain ⟨fold, sw⟩ := ladder_fold secret (decodeFixed peer) (decodeFixed ladderA24) _ _ hx toS_a24 hb
    (List.range' 0 255) (⟨fieldConstant 1, fieldConstant 0⟩, ⟨decodeFixed peer, fieldConstant 1⟩, 0)
    (Nat.zero_le 1) (fun i hi => by simp at hi; omega)
  have init : toState ((⟨fieldConstant 1, fieldConstant 0⟩ : LadderPoint), (⟨decodeFixed peer, fieldConstant 1⟩ : LadderPoint), 0) =
      ⟨1, 0, Fin.ofNat X25519Spec.p (X25519Spec.decodeUCoordinate peer), 1, 0⟩ := by
    unfold toState; simp only [toS_one, toS_zero, hx]
  rw [ladderBits_eq, init] at fold
  unfold x25519 X25519Spec.x25519 X25519Spec.ladder
  simp only
  rw [encodeField_eq, encodeU_eq, ← fold, ← final_eq _ sw, ← toS_val, Nat.mod_eq_of_lt (Fin.isLt _)]

theorem basePoint_eq : basePoint = X25519Spec.basePoint := by decide

/-- `Curve25519.x25519_public` is `X25519(k, 9)`. -/
theorem x25519Public_eq (secret : List Nat) (hsl : secret.length = 32) (hso : ∀ b ∈ secret, b < 256) :
    x25519Public secret = X25519Spec.x25519 secret X25519Spec.basePoint := by
  unfold x25519Public
  rw [x25519_eq secret basePoint hsl hso (by decide) (by decide), basePoint_eq]

/-- **`NetX25519.x25519_public`**: `NONE` unless the secret has 32 octets, else `X25519(k, 9)`. -/
theorem netX25519Public_eq (secret : List Nat) (hso : ∀ b ∈ secret, b < 256) :
    netX25519Public secret =
      if secret.length = 32 then some (X25519Spec.x25519 secret X25519Spec.basePoint) else none := by
  unfold netX25519Public
  by_cases h : secret.length = 32
  · rw [if_neg (fun n => n h), if_pos h, x25519Public_eq secret h hso]
  · rw [if_pos h, if_neg h]

theorem foldl_or_zero : ∀ (l : List Nat) (acc : Nat),
    l.foldl (fun combined octet => combined ||| octet) acc = 0 ↔ acc = 0 ∧ ∀ x ∈ l, x = 0 := by
  intro l
  induction l with
  | nil => intro acc; simp
  | cons x l ih =>
    intro acc
    rw [List.foldl_cons, ih, Nat.or_eq_zero_iff]
    simp only [List.mem_cons, forall_eq_or_imp, and_assoc]

theorem spec_length (k u : List Nat) : (X25519Spec.x25519 k u).length = 32 := by
  unfold X25519Spec.x25519 X25519Spec.encodeUCoordinate
  simp [X25519Spec.bits]

/-- **`NetX25519.x25519_agree`**: `NONE` exactly when an input is not 32 octets
or the RFC 7748 output is all zero (§6.1); otherwise that output. -/
theorem x25519Agree_eq (secret peer : List Nat) (hso : ∀ b ∈ secret, b < 256) (hpo : ∀ b ∈ peer, b < 256) :
    x25519Agree secret peer =
      if secret.length = 32 ∧ peer.length = 32 then
        (if X25519Spec.x25519 secret peer = List.replicate 32 0 then none else some (X25519Spec.x25519 secret peer))
      else none := by
  unfold x25519Agree
  by_cases h : secret.length = 32 ∧ peer.length = 32
  · rw [if_neg (by omega), if_pos h]
    simp only
    rw [x25519_eq secret peer h.1 hso h.2 hpo]
    have z : (X25519Spec.x25519 secret peer).foldl (fun combined octet => combined ||| octet) 0 = 0 ↔
        X25519Spec.x25519 secret peer = List.replicate 32 0 := by
      rw [foldl_or_zero, List.eq_replicate_iff]
      simp [spec_length]
    by_cases e : X25519Spec.x25519 secret peer = List.replicate 32 0
    · rw [if_pos (z.mpr e), if_pos e]
    · rw [if_neg (fun n => e (z.mp n)), if_neg e]
  · rw [if_pos (by omega), if_neg h]

end NetCrypto.X25519Impl
