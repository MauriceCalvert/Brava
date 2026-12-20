import NetCrypto.P256Words

/-!
`zero_mask` (NetP256) and the octet selection of `to_bytes`
(NetMontgomery) at word and octet level.

* `zeroMask_eq`: `zero_mask` of 32-bit limbs is 1 exactly when their
  value is 0, and 0 otherwise. The source ORs the limbs together and
  returns the bit above 32 of `2^32 - aggregate`.
* `select_some_iff`, `select_value`: `to_bytes` takes the little-endian
  octets `L` of the canonical residue, keeps the low `size` of them in
  big-endian order and ORs the rest into `excess`. It returns a value
  exactly when `L` is below `256^size`, and that value encodes `L`.
* `octets_value`: the octets cut from the limbs (`shift_right` by
  `8 i`, mask 255) have the limbs' value.
-/
namespace NetCrypto.P256Encode
open NetCrypto.P256Words

local notation "radix" => (4294967296 : Nat)

/-! ### `zero_mask` -/

def orAll (ws : List Nat) : Nat := ws.foldl (· ||| ·) 0

theorem foldl_or_eq_zero : ∀ (ws : List Nat) (a : Nat),
    ws.foldl (· ||| ·) a = 0 ↔ a = 0 ∧ ∀ w ∈ ws, w = 0
  | [], a => by simp
  | w :: ws, a => by
    rw [List.foldl_cons, foldl_or_eq_zero ws (a ||| w), Nat.or_eq_zero_iff]
    simp only [List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩

theorem foldl_or_lt : ∀ (ws : List Nat) (a : Nat), a < radix → Limbs ws →
    ws.foldl (· ||| ·) a < radix
  | [], _, h, _ => h
  | w :: ws, a, h, hl => by
    rw [limbs_cons] at hl
    rw [List.foldl_cons]
    apply foldl_or_lt ws _ _ hl.2
    have e : radix = 2 ^ 32 := rfl
    rw [e] at h ⊢
    exact Nat.or_lt_two_pow h (e ▸ hl.1)

theorem val_eq_zero_iff : ∀ (ws : List Nat), val ws = 0 ↔ ∀ w ∈ ws, w = 0
  | [] => by simp [val]
  | w :: ws => by
    simp only [val, List.mem_cons, forall_eq_or_imp, ← val_eq_zero_iff ws]
    omega

/-- `zero_mask(value)`: `CarryBit(shift_right(2^32 - aggregate, 32))`. -/
def zeroMask (ws : List Nat) : Nat := (radix - orAll ws) / radix

theorem zeroMask_eq (ws : List Nat) (h : Limbs ws) :
    zeroMask ws = if val ws = 0 then 1 else 0 := by
  have lt := foldl_or_lt ws 0 (by decide) h
  have z := foldl_or_eq_zero ws 0
  unfold zeroMask orAll
  by_cases hv : val ws = 0
  · have : ws.foldl (· ||| ·) 0 = 0 := z.2 ⟨rfl, (val_eq_zero_iff ws).1 hv⟩
    rw [if_pos hv, this]
  · have : ws.foldl (· ||| ·) 0 ≠ 0 := fun e => hv ((val_eq_zero_iff ws).2 (z.1 e).2)
    rw [if_neg hv]
    apply Nat.div_eq_of_lt
    omega

/-! ### Octets of the limbs -/

/-- Little-endian value of octets. -/
def bval : List Nat → Nat
  | [] => 0
  | o :: os => o + 256 * bval os

/-- The four octets of one limb, low first, as the source cuts them:
`bit_and(shift_right(word, 8 i), 255)` for `i` in `0..3`. -/
def octetsOf (w : Nat) : List Nat := [0, 1, 2, 3].map fun i => (w >>> (i * 8)) &&& 255

def octets : List Nat → List Nat
  | [] => []
  | w :: ws => octetsOf w ++ octets ws

theorem bval_append : ∀ (as bs : List Nat),
    bval (as ++ bs) = bval as + 256 ^ as.length * bval bs
  | [], bs => by simp [bval]
  | a :: as, bs => by
    simp only [List.cons_append, bval, bval_append as bs, List.length_cons, Nat.pow_succ]
    rw [Nat.mul_add, Nat.add_assoc, ← Nat.mul_assoc, Nat.mul_comm 256 (256 ^ as.length)]

theorem octetsOf_value (w : Nat) (h : w < radix) : bval (octetsOf w) = w := by
  simp only [octetsOf, List.map, bval, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod _ 8]
  omega

theorem octetsOf_length (w : Nat) : (octetsOf w).length = 4 := rfl

theorem octets_value : ∀ (ws : List Nat), Limbs ws → bval (octets ws) = val ws
  | [], _ => rfl
  | w :: ws, h => by
    rw [limbs_cons] at h
    simp only [octets, val, bval_append, octetsOf_value w h.1, octetsOf_length, octets_value ws h.2]

theorem octets_lt : ∀ (ws : List Nat), ∀ o ∈ octets ws, o < 256
  | [], _, h => by simp [octets] at h
  | w :: ws, o, h => by
    simp only [octets, List.mem_append] at h
    rcases h with h | h
    · simp only [octetsOf, List.map, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl <;>
        exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    · exact octets_lt ws o h

/-! ### The selection -/

/-- The selection loop of `to_bytes` on the little-endian octets `L`:
the low `size` octets, in big-endian order, unless an octet above them is
nonzero. -/
def select (L : List Nat) (size : Nat) : Option (List Nat) :=
  if (L.drop size).foldl (· ||| ·) 0 ≠ 0 then none else some (L.take size).reverse

/-- Big-endian value of octets. -/
def beval (os : List Nat) : Nat := bval os.reverse

theorem bval_eq_zero_iff : ∀ (os : List Nat), bval os = 0 ↔ ∀ o ∈ os, o = 0
  | [] => by simp [bval]
  | o :: os => by
    simp only [bval, List.mem_cons, forall_eq_or_imp, ← bval_eq_zero_iff os]
    omega

theorem bval_lt : ∀ (os : List Nat), (∀ o ∈ os, o < 256) → bval os < 256 ^ os.length
  | [], _ => by simp [bval]
  | o :: os, h => by
    have ho := h o (List.mem_cons_self ..)
    have ih := bval_lt os (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [bval, List.length_cons, Nat.pow_succ]
    have : 256 * bval os + 256 ≤ 256 * 256 ^ os.length := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ ih
    rw [Nat.mul_comm (256 ^ os.length)]
    omega

theorem bval_split (L : List Nat) (size : Nat) :
    bval L = bval (L.take size) + 256 ^ (L.take size).length * bval (L.drop size) := by
  rw [← bval_append, List.take_append_drop]

/-- `to_bytes` returns a value exactly when the octets fit in `size`. -/
theorem select_some_iff (L : List Nat) (size : Nat) (hs : size ≤ L.length)
    (octet : ∀ o ∈ L, o < 256) :
    (select L size).isSome ↔ bval L < 256 ^ size := by
  have hlen : (L.take size).length = size := by simp [List.length_take]; omega
  have low := bval_lt (L.take size) (fun o h => octet o (List.mem_of_mem_take h))
  rw [hlen] at low
  have split := bval_split L size
  rw [hlen] at split
  have z := foldl_or_eq_zero (L.drop size) 0
  have bz := bval_eq_zero_iff (L.drop size)
  unfold select
  by_cases hd : (L.drop size).foldl (· ||| ·) 0 = 0
  · simp only [hd, ne_eq, not_true_eq_false, ite_false, Option.isSome_some, true_iff]
    have : bval (L.drop size) = 0 := bz.2 (z.1 hd).2
    rw [this] at split; omega
  · simp only [ne_eq, hd, not_false_eq_true, ite_true, Option.isSome_none, Bool.false_eq_true,
      false_iff, Nat.not_lt]
    have : bval (L.drop size) ≠ 0 := fun e => hd (z.2 ⟨rfl, bz.1 e⟩)
    have : 256 ^ size ≤ 256 ^ size * bval (L.drop size) :=
      Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero this)
    omega

/-- When `to_bytes` returns octets, their big-endian value is the value. -/
theorem select_value (L : List Nat) (size : Nat) (out : List Nat)
    (h : select L size = some out) : beval out = bval L := by
  unfold select at h
  by_cases hd : (L.drop size).foldl (· ||| ·) 0 = 0
  · simp only [hd, ne_eq, not_true_eq_false, ite_false, Option.some.injEq] at h
    subst h
    have : bval (L.drop size) = 0 :=
      (bval_eq_zero_iff _).2 ((foldl_or_eq_zero (L.drop size) 0).1 hd).2
    rw [beval, List.reverse_reverse, bval_split L size, this, Nat.mul_zero, Nat.add_zero]
  · simp [hd] at h

/-- `to_bytes(ring, value, size)` on the canonical limbs `ws` of a
residue: it returns a value exactly when the residue is below
`256^size`, and that value is the residue's big-endian encoding. -/
theorem to_bytes_spec (ws : List Nat) (h : Limbs ws) (size : Nat) (hs : size ≤ 4 * ws.length) :
    ((select (octets ws) size).isSome ↔ val ws < 256 ^ size) ∧
      ∀ out, select (octets ws) size = some out → beval out = val ws := by
  have len : ∀ (ws : List Nat), (octets ws).length = 4 * ws.length := by
    intro ws; induction ws with
    | nil => rfl
    | cons w ws ih => simp only [octets, List.length_append, octetsOf_length, ih, List.length_cons]; omega
  refine ⟨?_, fun out ho => ?_⟩
  · rw [← octets_value ws h]
    exact select_some_iff _ _ (by rw [len]; exact hs) (octets_lt ws)
  · rw [← octets_value ws h]; exact select_value _ _ out ho

end NetCrypto.P256Encode
