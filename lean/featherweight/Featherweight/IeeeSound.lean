/-
Featherweight Brava — facts about the IEEE arithmetic of `Ieee` (finding #480).

The arithmetic is transparent, so its order properties are theorems, not
axioms: rounding to nearest is monotone (`rnd_mono`), the encoding of a rounded
magnitude is monotone in the key order (`posKey_mono`), the exact value of a
finite float is monotone in its key (`keyVal_mono`), and the key of an
operation's result on finite operands is a monotone function of the exact
result (`fltKey_fltAdd`, `fltKey_fltMul`, `fltKey_fltDiv`). From these the
proof layer's float intervals follow (`Proof.fadd` and the rest): the
result of an operation on operands in two intervals lies between the
roundings of the extreme exact results.
-/
import Featherweight.Ieee

namespace Core.IeeeSound

open Core

/-! ## Rationals -/

theorem div_le_div_r {x y c : Rat} (h : x ≤ y) (hc : 0 < c) : x / c ≤ y / c := by
  rw [Rat.div_def, Rat.div_def]
  exact Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.inv_pos.2 hc))

theorem two_pow_pos (k : Nat) : (0 : Rat) < (2 : Rat) ^ k := Rat.pow_pos (by grind)

/-! ## Rounding to an integer, ties to even -/

/-- The integer `rne` rounds to. -/
def rneI (x : Rat) : Int :=
  let n := x.floor
  let r := x - n
  if r < 1 / 2 then n else if 1 / 2 < r then n + 1 else if n % 2 = 0 then n else n + 1

theorem rne_eq (x : Rat) : rne x = (rneI x).toNat := rfl

theorem rneI_bounds (x : Rat) : x.floor ≤ rneI x ∧ rneI x ≤ x.floor + 1 := by
  unfold rneI; dsimp only; split <;> (try split) <;> (try split) <;> omega

theorem rneI_mono {x y : Rat} (h : x ≤ y) : rneI x ≤ rneI y := by
  have hf := Rat.floor_monotone h
  rcases Int.lt_or_eq_of_le hf with hlt | heq
  · have := rneI_bounds x; have := rneI_bounds y; omega
  · unfold rneI; dsimp only
    rw [heq]
    have : x - (y.floor : Rat) ≤ y - (y.floor : Rat) := by grind
    split <;> split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> grind

theorem rneI_int (m : Int) : rneI (m : Rat) = m := by
  unfold rneI; dsimp only; rw [Rat.floor_intCast]
  have : (m : Rat) - (m : Rat) = 0 := by grind
  rw [this, if_pos (by grind)]

theorem rne_mono {x y : Rat} (h : x ≤ y) : rne x ≤ rne y := by
  rw [rne_eq, rne_eq]; have := rneI_mono h; omega

theorem rne_nat (m : Nat) : rne (m : Rat) = m := by
  rw [rne_eq]; have h := rneI_int (m : Int)
  rw [show ((m : Int) : Rat) = (m : Rat) by norm_cast] at h; rw [h]; omega

/-! ## Rounding to the format is monotone -/

/-- Rounding at a fixed quantum `2^k` is monotone. -/
theorem rk_mono {x y : Rat} (k : Nat) (h : x ≤ y) :
    rne (x / (2 : Rat) ^ k) * 2 ^ k ≤ rne (y / (2 : Rat) ^ k) * 2 ^ k :=
  Nat.mul_le_mul_right _ (rne_mono (div_le_div_r h (two_pow_pos k)))

/-- A power of two at or above the quantum is on the grid. -/
theorem rk_pow {k L : Nat} (h : k ≤ L) : rne (((2 ^ L : Nat) : Rat) / (2 : Rat) ^ k) * 2 ^ k = 2 ^ L := by
  have hL : 2 ^ L = 2 ^ (L - k) * 2 ^ k := by rw [← Nat.pow_add]; congr 1; omega
  have hne : (2 : Rat) ^ k ≠ 0 := Rat.ne_of_gt (two_pow_pos k)
  have : ((2 ^ L : Nat) : Rat) / (2 : Rat) ^ k = ((2 ^ (L - k) : Nat) : Rat) := by
    rw [hL, Rat.natCast_mul, Rat.natCast_pow 2 k]
    exact Rat.mul_div_cancel hne
  rw [this, rne_nat, ← Nat.pow_add]; congr 1; omega

theorem log2_mono {a b : Nat} (h : a ≤ b) : a.log2 ≤ b.log2 := by
  by_cases ha : a = 0
  · subst ha; simp [Nat.log2_zero]
  · rw [Nat.le_log2 (by omega)]
    exact Nat.le_trans (Nat.log2_self_le ha) h

theorem qexp_mono (f : Fmt) {x y : Rat} (h : x ≤ y) : qexp f x ≤ qexp f y := by
  unfold qexp
  have := log2_mono (Int.toNat_le_toNat (Rat.floor_monotone h))
  omega

theorem floor_nonneg {x : Rat} (h : 0 ≤ x) : 0 ≤ x.floor := by
  have := Rat.floor_monotone h
  rwa [show (0 : Rat) = ((0 : Int) : Rat) by rfl, Rat.floor_intCast] at this

/-- `x ≥ 0` lies below `2^(log2 ⌊x⌋ + 1)`. -/
theorem lt_two_pow_log {x : Rat} (h : 0 ≤ x) :
    x < ((2 ^ (Nat.log2 x.floor.toNat + 1) : Nat) : Rat) := by
  have h1 := Rat.lt_floor_add_one x
  have h0 := floor_nonneg h
  have h2 : x.floor.toNat < 2 ^ (Nat.log2 x.floor.toNat + 1) := Nat.lt_log2_self
  have h3 : x.floor + 1 ≤ ((2 ^ (Nat.log2 x.floor.toNat + 1) : Nat) : Int) := by omega
  have h4 : ((x.floor + 1 : Int) : Rat) ≤ (((2 ^ (Nat.log2 x.floor.toNat + 1) : Nat) : Int) : Rat) :=
    Rat.intCast_le_intCast.2 h3
  rw [show (((2 ^ (Nat.log2 x.floor.toNat + 1) : Nat) : Int) : Rat)
    = ((2 ^ (Nat.log2 x.floor.toNat + 1) : Nat) : Rat) by norm_cast] at h4
  grind

/-- `2^(log2 ⌊y⌋) ≤ y` when `⌊y⌋ ≥ 1`. -/
theorem two_pow_log_le {y : Rat} (h : 1 ≤ y.floor.toNat) :
    ((2 ^ (Nat.log2 y.floor.toNat) : Nat) : Rat) ≤ y := by
  have h1 := Nat.log2_self_le (n := y.floor.toNat) (by omega)
  have h2 := Rat.floor_le y
  have h3 : ((2 ^ (Nat.log2 y.floor.toNat) : Nat) : Int) ≤ y.floor := by omega
  have h4 := Rat.intCast_le_intCast.2 h3
  rw [show (((2 ^ (Nat.log2 y.floor.toNat) : Nat) : Int) : Rat)
    = ((2 ^ (Nat.log2 y.floor.toNat) : Nat) : Rat) by norm_cast] at h4
  exact Rat.le_trans h4 h2

theorem prec_pos (f : Fmt) : 1 ≤ f.prec := by cases f <;> decide

/-- **Rounding is monotone** (R-02-FLOAT-ROUNDING): on non-negative rationals, `x ≤ y`
gives `rnd x ≤ rnd y`. Within one binade both round on one grid; across binades the power
of two between them is on both grids and separates the results. -/
theorem rnd_mono (f : Fmt) {x y : Rat} (hx : 0 ≤ x) (h : x ≤ y) : rnd f x ≤ rnd f y := by
  unfold rnd; dsimp only
  have hk := qexp_mono f h
  rcases Nat.lt_or_eq_of_le hk with hlt | heq
  · have hp := prec_pos f
    have hLy : f.prec ≤ Nat.log2 y.floor.toNat := by unfold qexp at hlt; omega
    have hLx : Nat.log2 x.floor.toNat < Nat.log2 y.floor.toNat := by unfold qexp at hlt; omega
    have hqx : qexp f x ≤ Nat.log2 y.floor.toNat := by unfold qexp at hlt ⊢; omega
    have hqy : qexp f y ≤ Nat.log2 y.floor.toNat := by unfold qexp at hlt ⊢; omega
    have hny : 1 ≤ y.floor.toNat := by
      rcases Nat.eq_zero_or_pos y.floor.toNat with h0 | h0
      · rw [h0, Nat.log2_zero] at hLy; omega
      · omega
    have hxt : x ≤ ((2 ^ (Nat.log2 y.floor.toNat) : Nat) : Rat) := by
      have := lt_two_pow_log hx
      have hpow : (2 ^ (Nat.log2 x.floor.toNat + 1) : Nat) ≤ 2 ^ (Nat.log2 y.floor.toNat) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have := Rat.natCast_le_natCast.2 hpow; grind
    have hty := two_pow_log_le hny
    have e1 := rk_mono (qexp f x) hxt
    rw [rk_pow hqx] at e1
    have e2 := rk_mono (qexp f y) hty
    rw [rk_pow hqy] at e2
    omega
  · rw [heq]; exact rk_mono _ h

theorem rnd_zero (f : Fmt) : rnd f 0 = 0 := by
  unfold rnd; dsimp only
  rw [show (0 : Rat) / (2 : Rat) ^ qexp f 0 = ((0 : Nat) : Rat) by rw [Rat.div_def]; simp]
  rw [rne_nat]; simp

/-! ## Bits as numbers -/

theorem toNat_mask (b : UInt64) : (b &&& 0x7FFFFFFFFFFFFFFF).toNat = b.toNat % 2 ^ 63 := by
  rw [UInt64.toNat_and]
  rw [show (0x7FFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 63 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem fmag_eq (b : UInt64) : fmag b = b.toNat % 2 ^ 63 := toNat_mask b

theorem shr63 (b : UInt64) : (b >>> 63).toNat = b.toNat / 2 ^ 63 := by
  rw [UInt64.toNat_shiftRight]
  rw [show (63 : UInt64).toNat % 64 = 63 by rfl, Nat.shiftRight_eq_div_pow]

theorem sign0_eq (b : UInt64) : (b >>> 63 == 0) = decide (b.toNat < 2 ^ 63) := by
  have h := shr63 b
  have hb := b.toNat_lt
  by_cases hc : b.toNat < 2 ^ 63
  · have : b >>> 63 = 0 := UInt64.toNat_inj.1 (by rw [h]; simp; omega)
    simp [this, hc]
  · have : b >>> 63 ≠ 0 := fun e => by rw [e] at h; simp at h; omega
    simp [this, hc]

theorem fneg?_eq (b : UInt64) : fneg? b = decide (2 ^ 63 ≤ b.toNat) := by
  unfold fneg?
  have h := shr63 b
  have hb := b.toNat_lt
  have e : (b >>> 63 == 1) = decide ((b >>> 63).toNat = 1) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    exact ⟨fun h' => by rw [h']; rfl, fun h' => UInt64.toNat_inj.1 (by rw [h']; rfl)⟩
  rw [e, h]; simp only [decide_eq_decide]; omega

theorem fltKey_eq (b : UInt64) :
    fltKey b = if b.toNat < 2 ^ 63 then ((b.toNat % 2 ^ 63 : Nat) : Int) else -((b.toNat % 2 ^ 63 : Nat) : Int) := by
  unfold fltKey; dsimp only; rw [toNat_mask, sign0_eq]; simp

theorem natAbs_fltKey (b : UInt64) : (fltKey b).natAbs = fmag b := by
  rw [fltKey_eq, fmag_eq]; split <;> omega

theorem signBit_toNat : signBit.toNat = 2 ^ 63 := by decide

theorem toNat_ofNat63 {n : Nat} (h : n < 2 ^ 63) : (UInt64.ofNat n).toNat = n := by
  rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)

theorem fltKey_ofNat {n : Nat} (h : n < 2 ^ 63) : fltKey (UInt64.ofNat n) = n := by
  rw [fltKey_eq, toNat_ofNat63 h]
  rw [if_pos h, Nat.mod_eq_of_lt h]

theorem toNat_add_sign {n : Nat} (h : n < 2 ^ 63) : (UInt64.ofNat n + signBit).toNat = n + 2 ^ 63 := by
  rw [UInt64.toNat_add, toNat_ofNat63 h, signBit_toNat]; exact Nat.mod_eq_of_lt (by omega)

theorem fltKey_ofNat_sign {n : Nat} (h : n < 2 ^ 63) : fltKey (UInt64.ofNat n + signBit) = -(n : Int) := by
  rw [fltKey_eq, toNat_add_sign h, if_neg (by omega)]
  have : (n + 2 ^ 63) % 2 ^ 63 = n := by omega
  rw [this]

theorem toNat_neg (b : UInt64) : (fltNeg b).toNat = (b.toNat + 2 ^ 63) % 2 ^ 64 := by
  unfold fltNeg; rw [UInt64.toNat_add, signBit_toNat]

theorem fltKey_neg (b : UInt64) : fltKey (fltNeg b) = -fltKey b := by
  have hb := b.toNat_lt
  rw [fltKey_eq, fltKey_eq, toNat_neg]
  by_cases hc : b.toNat < 2 ^ 63
  · rw [if_pos hc, if_neg (by omega)]; omega
  · rw [if_neg hc, if_pos (by omega)]; omega

theorem fmag_neg (b : UInt64) : fmag (fltNeg b) = fmag b := by
  have hb := b.toNat_lt
  rw [fmag_eq, fmag_eq, toNat_neg]; omega

/-! ## Encoding a rounded magnitude -/

theorem div_lt_253 {u s : Nat} (h : Nat.log2 u ≤ s + 52) : u / 2 ^ s < 2 ^ 53 := by
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s), ← Nat.pow_add]
  have := Nat.lt_log2_self (n := u)
  exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))

theorem encMag_mono {u u' : Nat} (h : u ≤ u') : encMag u ≤ encMag u' := by
  unfold encMag; dsimp only
  have hl := log2_mono h
  by_cases hs : Nat.log2 u - 52 = Nat.log2 u' - 52
  · rw [hs]; have := Nat.div_le_div_right (c := 2 ^ (Nat.log2 u' - 52)) h; omega
  · have h1 : u / 2 ^ (Nat.log2 u - 52) < 2 ^ 53 := div_lt_253 (by omega)
    have h2 : 2 ^ 52 ≤ u' / 2 ^ (Nat.log2 u' - 52) := by
      rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _), ← Nat.pow_add]
      have hu' : u' ≠ 0 := by intro e; subst e; simp [Nat.log2_zero] at hl hs; omega
      have := Nat.log2_self_le hu'
      exact Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega)) this
    have h3 : Nat.log2 u - 52 + 1 ≤ Nat.log2 u' - 52 := by omega
    have h4 := Nat.mul_le_mul_right (2 ^ 52) h3
    rw [Nat.add_mul, Nat.one_mul] at h4
    omega

theorem encMag_lt {u : Nat} (h : u < 2 ^ 2098) : encMag u < infMag := by
  unfold encMag; dsimp only
  by_cases hu : u = 0
  · subst hu; decide
  · have hl : Nat.log2 u < 2098 := (Nat.log2_lt hu).2 h
    have h1 : u / 2 ^ (Nat.log2 u - 52) < 2 ^ 53 := div_lt_253 (by omega)
    have h2 : Nat.log2 u - 52 ≤ 2045 := by omega
    have h3 := Nat.mul_le_mul_right (2 ^ 52) h2
    unfold infMag; omega

theorem ovf_le (f : Fmt) : f.ovf ≤ 2 ^ 2098 := by
  cases f
  · exact Nat.pow_le_pow_right (by omega) (by omega)
  · exact Nat.le_refl _


theorem posKey_mono (f : Fmt) {u u' : Nat} (h : u ≤ u') : posKey f u ≤ posKey f u' := by
  unfold posKey
  split
  · rw [if_pos (by omega)]; exact Int.le_refl _
  · rename_i hu
    split
    · have := encMag_lt (Nat.lt_of_lt_of_le (Nat.lt_of_not_le hu) (ovf_le f)); omega
    · have := encMag_mono h; omega

theorem posKey_nonneg (f : Fmt) (u : Nat) : 0 ≤ posKey f u := by unfold posKey; split <;> omega

theorem posKey_le (f : Fmt) (u : Nat) : posKey f u ≤ infMag := by
  unfold posKey; split
  · exact Int.le_refl _
  · rename_i hu; have := encMag_lt (Nat.lt_of_lt_of_le (Nat.lt_of_not_le hu) (ovf_le f)); omega

theorem ovf_pos (f : Fmt) : 0 < f.ovf := by cases f <;> exact Nat.two_pow_pos _

theorem encMag_zero : encMag 0 = 0 := rfl

theorem posKey_zero (f : Fmt) : posKey f 0 = 0 := by
  unfold posKey; rw [if_neg (by have := ovf_pos f; omega), encMag_zero]; rfl

theorem infMag_lt : infMag < 2 ^ 63 := by decide

theorem encPos_eq (f : Fmt) (u : Nat) : ∃ n, n < 2 ^ 63 ∧ n ≤ infMag ∧ encPos f u = UInt64.ofNat n ∧ (n : Int) = posKey f u := by
  unfold encPos posKey
  split
  · exact ⟨infMag, infMag_lt, Nat.le_refl _, rfl, rfl⟩
  · rename_i hu
    have := encMag_lt (Nat.lt_of_lt_of_le (Nat.lt_of_not_le hu) (ovf_le f))
    exact ⟨encMag u, Nat.lt_trans this infMag_lt, Nat.le_of_lt this, rfl, rfl⟩


theorem rkey_mono (f : Fmt) {r r' : Rat} (h : r ≤ r') : rkey f r ≤ rkey f r' := by
  unfold rkey
  by_cases h1 : 0 ≤ r
  · rw [if_pos h1, if_pos (Rat.le_trans h1 h)]; exact posKey_mono f (rnd_mono f h1 h)
  · rw [if_neg h1]
    by_cases h2 : 0 ≤ r'
    · rw [if_pos h2]; have := posKey_nonneg f (rnd f (-r)); have := posKey_nonneg f (rnd f r'); omega
    · rw [if_neg h2]
      have := posKey_mono f (rnd_mono f (x := -r') (y := -r) (by grind) (Rat.neg_le_neg h))
      omega

theorem fltKey_fround (f : Fmt) (z : Bool) (r : Rat) : fltKey (fround f z r) = rkey f r := by
  unfold fround rkey
  by_cases h0 : r = 0
  · subst h0; rw [if_pos rfl, if_pos Rat.le_refl, rnd_zero, posKey_zero]
    cases z <;> decide
  · rw [if_neg h0]
    by_cases hp : 0 < r
    · rw [if_pos hp, if_pos (Rat.le_of_lt hp)]
      obtain ⟨n, hn, -, he, hk⟩ := encPos_eq f (rnd f r)
      rw [he, fltKey_ofNat hn, hk]
    · rw [if_neg hp, if_neg (by grind)]
      obtain ⟨n, hn, -, he, hk⟩ := encPos_eq f (rnd f (-r))
      rw [he, fltKey_ofNat_sign hn, hk]

theorem fround_not_nan (f : Fmt) (z : Bool) (r : Rat) : fnan? (fround f z r) = false := by
  unfold fnan? fround
  split
  · cases z <;> decide
  · split
    · obtain ⟨n, hn, hle, he, -⟩ := encPos_eq f (rnd f r)
      rw [he, fmag_eq, toNat_ofNat63 hn]; simp; omega
    · obtain ⟨n, hn, hle, he, -⟩ := encPos_eq f (rnd f (-r))
      rw [he, fmag_eq, toNat_add_sign hn]; simp; omega

/-! ## Exact values are monotone in the key -/

theorem units_lt (m : Nat) : units m < 2 ^ 52 * 2 ^ (m / 2 ^ 52) := by
  unfold units
  split
  · rename_i h; rw [h]; simp; omega
  · rename_i h
    have hr : 2 ^ 52 + m % 2 ^ 52 < 2 ^ 52 * 2 := by omega
    have e : 2 ^ (m / 2 ^ 52) = 2 ^ (m / 2 ^ 52 - 1) * 2 := by
      rw [← Nat.pow_succ]; congr 1; omega
    rw [e]
    calc (2 ^ 52 + m % 2 ^ 52) * 2 ^ (m / 2 ^ 52 - 1) < (2 ^ 52 * 2) * 2 ^ (m / 2 ^ 52 - 1) :=
          Nat.mul_lt_mul_of_pos_right hr (Nat.two_pow_pos _)
      _ = 2 ^ 52 * (2 ^ (m / 2 ^ 52 - 1) * 2) := by rw [Nat.mul_assoc, Nat.mul_comm 2]

theorem units_ge {m : Nat} (h : m / 2 ^ 52 ≠ 0) : 2 ^ 52 * 2 ^ (m / 2 ^ 52 - 1) ≤ units m := by
  unfold units; rw [if_neg h]
  exact Nat.mul_le_mul_right _ (by omega)

theorem units_mono {m m' : Nat} (h : m ≤ m') : units m ≤ units m' := by
  have he : m / 2 ^ 52 ≤ m' / 2 ^ 52 := Nat.div_le_div_right h
  by_cases hs : m / 2 ^ 52 = m' / 2 ^ 52
  · unfold units
    rw [hs]
    have hr : m % 2 ^ 52 ≤ m' % 2 ^ 52 := by omega
    split
    · exact hr
    · exact Nat.mul_le_mul_right _ (by omega)
  · have h1 := units_lt m
    have h2 := units_ge (m := m') (by omega)
    have h3 : 2 ^ 52 * 2 ^ (m / 2 ^ 52) ≤ 2 ^ 52 * 2 ^ (m' / 2 ^ 52 - 1) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
    omega

theorem units_zero : units 0 = 0 := rfl

theorem units_pos {m : Nat} (h : 0 < m) : 0 < units m := by
  unfold units
  split
  · omega
  · exact Nat.mul_pos (by omega) (Nat.two_pow_pos _)

theorem keyVal_mono {k k' : Int} (h : k ≤ k') : keyVal k ≤ keyVal k' := by
  unfold keyVal
  by_cases h1 : 0 ≤ k
  · rw [if_pos h1, if_pos (by omega)]
    have := units_mono (m := k.toNat) (m' := k'.toNat) (by omega); omega
  · rw [if_neg h1]
    by_cases h2 : 0 ≤ k'
    · rw [if_pos h2]; omega
    · rw [if_neg h2]
      have := units_mono (m := (-k').toNat) (m' := (-k).toNat) (by omega); omega

theorem keyVal_neg (k : Int) : keyVal (-k) = -keyVal k := by
  unfold keyVal
  by_cases h0 : k = 0
  · subst h0; simp [units_zero]
  · by_cases h1 : 0 ≤ k
    · rw [if_neg (by omega), if_pos h1]; simp
    · rw [if_pos (by omega), if_neg h1]; simp

theorem keyVal_pos {k : Int} (h : 0 < k) : 0 < keyVal k := by
  unfold keyVal; rw [if_pos (by omega)]
  have := units_pos (m := k.toNat) (by omega); omega

theorem keyVal_neg_of_neg {k : Int} (h : k < 0) : keyVal k < 0 := by
  have := keyVal_pos (k := -k) (by omega)
  rw [keyVal_neg] at this; omega

/-! ## The operations on finite operands -/

/-- A finite float: neither NaN nor ±∞. -/
def Finite (b : UInt64) : Prop := fnan? b = false ∧ finf? b = false

/-- A float whose key lies strictly between those of `-∞` and `+∞` is finite. -/
theorem finite_of_key {b : UInt64} (h1 : -(infMag : Int) < fltKey b) (h2 : fltKey b < infMag) :
    Finite b := by
  have := natAbs_fltKey b
  have : fmag b < infMag := by omega
  unfold Finite fnan? finf?; constructor
  · simp; omega
  · simp; omega

theorem finite_neg {b : UInt64} (h : Finite b) : Finite (fltNeg b) := by
  unfold Finite fnan? finf? at *; rw [fmag_neg]; exact h

theorem nan_neg (b : UInt64) : fnan? (fltNeg b) = fnan? b := by unfold fnan?; rw [fmag_neg]

theorem fltKey_fltAdd (f : Fmt) {a b : UInt64} (ha : Finite a) (hb : Finite b) :
    fltKey (fltAdd f a b) = rkey f ((keyVal (fltKey a) + keyVal (fltKey b) : Int) : Rat) ∧
      fnan? (fltAdd f a b) = false := by
  unfold fltAdd
  simp only [ha.1, hb.1, ha.2, hb.2, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  exact ⟨fltKey_fround .., fround_not_nan ..⟩

theorem fltKey_fltSub (f : Fmt) {a b : UInt64} (ha : Finite a) (hb : Finite b) :
    fltKey (fltSub f a b) = rkey f ((keyVal (fltKey a) - keyVal (fltKey b) : Int) : Rat) ∧
      fnan? (fltSub f a b) = false := by
  unfold fltSub
  have := fltKey_fltAdd f ha (finite_neg hb)
  rw [fltKey_neg, keyVal_neg] at this
  rw [← Int.sub_eq_add_neg] at this
  exact this

theorem fltKey_fltMul (f : Fmt) {a b : UInt64} (ha : Finite a) (hb : Finite b) :
    fltKey (fltMul f a b) = rkey f (((keyVal (fltKey a) * keyVal (fltKey b) : Int) : Rat) / (unitScale : Rat)) ∧
      fnan? (fltMul f a b) = false := by
  unfold fltMul
  simp only [ha.1, hb.1, ha.2, hb.2, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  exact ⟨fltKey_fround .., fround_not_nan ..⟩

/-- `a ** n` of a finite float: the exact power rounded once (`fltPow`). -/
theorem fltKey_fltPow (f : Fmt) (n : Nat) {a : UInt64} (ha : Finite a) :
    fltKey (fltPow f n a) = rkey f (((keyVal (fltKey a) ^ n * unitScale : Int) : Rat) / ((unitScale ^ n : Nat) : Rat)) ∧
      fnan? (fltPow f n a) = false := by
  unfold fltPow
  simp only [ha.1, ha.2, Bool.false_eq_true, ↓reduceIte]
  exact ⟨fltKey_fround .., fround_not_nan ..⟩

/-- The denominator of a power's exact value is positive. -/
theorem powScale_pos (n : Nat) : (0 : Rat) < ((unitScale ^ n : Nat) : Rat) :=
  Rat.natCast_lt_natCast.2 (Nat.pow_pos (Nat.two_pow_pos _))

theorem fltKey_fltDiv (f : Fmt) {a b : UInt64} (ha : Finite a) (hb : Finite b) (h0 : fmag b ≠ 0) :
    fltKey (fltDiv f a b) = rkey f (((keyVal (fltKey a) * unitScale : Int) : Rat) / ((keyVal (fltKey b) : Int) : Rat)) ∧
      fnan? (fltDiv f a b) = false := by
  unfold fltDiv
  simp only [ha.1, hb.1, ha.2, hb.2, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  rw [if_neg (by simpa using h0)]
  exact ⟨fltKey_fround .., fround_not_nan ..⟩

/-! ## Quotients over a box -/

theorem div_nonneg' {z y : Rat} (hz : 0 ≤ z) (hy : 0 < y) : 0 ≤ z / y := by
  rw [Rat.div_def]; exact Rat.mul_nonneg hz (Rat.le_of_lt (Rat.inv_pos.2 hy))

theorem div_nonpos' {z y : Rat} (hz : z ≤ 0) (hy : 0 < y) : z / y ≤ 0 := by
  have := div_nonneg' (z := -z) (by grind) hy
  rw [Rat.div_def, Rat.neg_mul] at this; rw [Rat.div_def]; grind

/-- A non-negative numerator over a larger positive divisor is smaller. -/
theorem div_anti {z y y' : Rat} (hz : 0 ≤ z) (hy : 0 < y) (h : y ≤ y') : z / y' ≤ z / y := by
  have hy' : 0 < y' := by grind
  refine Rat.not_lt.1 fun hl => ?_
  rw [Rat.lt_div_iff hy'] at hl
  have e : z / y * y = z := Rat.div_mul_cancel (Rat.ne_of_gt hy)
  have := Rat.mul_le_mul_of_nonneg_left h (div_nonneg' hz hy)
  grind

/-- A non-positive numerator over a larger positive divisor is larger. -/
theorem div_mono_np {z y y' : Rat} (hz : z ≤ 0) (hy : 0 < y) (h : y ≤ y') : z / y ≤ z / y' := by
  have := div_anti (z := -z) (by grind) hy h
  rw [Rat.div_def, Rat.div_def, Rat.neg_mul, Rat.neg_mul] at this
  rw [Rat.div_def, Rat.div_def]; grind

theorem neg_div_neg' (a b : Rat) : (-a) / (-b) = a / b := by
  rw [Rat.div_def, Rat.div_def, Rat.neg_mul]
  rw [show (-b)⁻¹ = -b⁻¹ by
    by_cases hb : b = 0
    · subst hb; simp
    · apply Rat.inv_eq_of_mul_eq_one; rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]; exact Rat.mul_inv_cancel b hb]
  rw [Rat.mul_neg, Rat.neg_neg]

/-- A quotient over a box with a positive divisor lies between the quotients at its corners. -/
theorem div_box_pos {x y A B C D : Rat} (hx1 : A ≤ x) (hx2 : x ≤ B) (hy1 : C ≤ y) (hy2 : y ≤ D) (hC : 0 < C) :
    (if 0 ≤ A then A / D else A / C) ≤ x / y ∧ x / y ≤ (if 0 ≤ B then B / C else B / D) := by
  have hy : 0 < y := by grind
  have l1 := div_le_div_r hx1 hy
  have u1 := div_le_div_r hx2 hy
  constructor
  · split
    · exact Rat.le_trans (div_anti (by assumption) hy hy2) l1
    · exact Rat.le_trans (div_mono_np (by grind) hC hy1) l1
  · split
    · exact Rat.le_trans u1 (div_anti (by assumption) hC hy1)
    · exact Rat.le_trans u1 (div_mono_np (by grind) hy hy2)

/-- The same with a negative divisor. -/
theorem div_box_neg {x y A B C D : Rat} (hx1 : A ≤ x) (hx2 : x ≤ B) (hy1 : C ≤ y) (hy2 : y ≤ D) (hD : D < 0) :
    (if B ≤ 0 then B / C else B / D) ≤ x / y ∧ x / y ≤ (if A ≤ 0 then A / D else A / C) := by
  have h := div_box_pos (x := -x) (y := -y) (A := -B) (B := -A) (C := -D) (D := -C)
    (Rat.neg_le_neg hx2) (Rat.neg_le_neg hx1) (Rat.neg_le_neg hy2) (Rat.neg_le_neg hy1) (by grind)
  rw [neg_div_neg'] at h
  have e1 : (0 ≤ -B) = (B ≤ 0) := propext ⟨fun h => by grind, fun h => by grind⟩
  have e2 : (0 ≤ -A) = (A ≤ 0) := propext ⟨fun h => by grind, fun h => by grind⟩
  simp only [e1, e2, neg_div_neg'] at h
  exact h

/-! ## Normalisation at binding -/

theorem expField (b : UInt64) : ((b >>> 52) &&& 0x7FF).toNat = b.toNat / 2 ^ 52 % 2 ^ 11 := by
  rw [UInt64.toNat_and, UInt64.toNat_shiftRight]
  rw [show (52 : UInt64).toNat % 64 = 52 by rfl, Nat.shiftRight_eq_div_pow,
    show (0x7FF : UInt64).toNat = 2 ^ 11 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem exp_ne_of_fmag {b : UInt64} (h : fmag b < infMag) : ((b >>> 52) &&& 0x7FF == 0x7FF) = false := by
  have e := expField b
  rw [fmag_eq] at h
  unfold infMag at h
  simp only [beq_eq_false_iff_ne, ne_eq]
  intro he
  rw [he] at e
  simp at e
  omega

theorem fmag_of_exp {b : UInt64} (h : ((b >>> 52) &&& 0x7FF == 0x7FF) = false) : fmag b < infMag := by
  have e := expField b
  rw [fmag_eq]; unfold infMag
  simp only [beq_eq_false_iff_ne, ne_eq] at h
  have hb := b.toNat_lt
  refine Nat.lt_of_not_le fun hc => h ?_
  apply UInt64.toNat_inj.1
  rw [e]; simp; omega

/-- A float that normalises was not NaN. -/
theorem nan_of_norm {b b' : UInt64} (h : normFloat b = some b') : fnan? b = false := by
  unfold normFloat at h
  split at h
  · cases h
  · rename_i he
    have := fmag_of_exp (by simpa using he)
    unfold fnan?; simp; omega

/-- A finite float normalises to one with the same key (`-0.0` to `+0.0`). -/
theorem normFloat_finite {b : UInt64} (h1 : -(infMag : Int) < fltKey b) (h2 : fltKey b < infMag) :
    ∃ b', normFloat b = some b' ∧ fltKey b' = fltKey b ∧ fnan? b' = false := by
  have ha := natAbs_fltKey b
  have hm : fmag b < infMag := by omega
  unfold normFloat
  rw [exp_ne_of_fmag hm]
  simp only [Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i hz
    refine ⟨0, rfl, ?_, by decide⟩
    have : fmag b = 0 := by unfold fmag; simp at hz; simp [hz]
    have e0 : fltKey 0 = 0 := by decide
    rw [e0]; omega
  · refine ⟨b, rfl, rfl, ?_⟩
    unfold fnan?; simp; omega

end Core.IeeeSound
