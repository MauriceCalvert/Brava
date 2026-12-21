/-
Featherweight Brava — the trusted base of `Math` (R-17-MATH-15): the accuracy of the library's
transcendental kernels, as named axioms.

IEEE 754 states what `+ - * /` and `sqrt` return; `Ieee` defines those operations and
`IeeeSound` proves their properties. `Math`'s transcendental functions are Brava code (the
kernels under `standard_source/Math/*_kernels.brava` and `llvm_compiler/Runtime/real*.brava`),
and their accuracy is the library's contract the way IEEE 754's is the hardware's: the spec
states it (R-17-MATH-15), and this file holds it, one axiom per function, as the only trusted
facts of the library beside Lean's three standard axioms (`Featherweight.Audit` lists them by
name and fails on any other).

What each axiom says. A kernel is an opaque constant (`lnKernel`, …; the `**` kernels are
`powKernel`, which `fltPowR` calls): the logic knows nothing of it but its axiom. For an
argument in the function's domain, the result is the core's own rounding (`rkey`, the rounding
of `Ieee`) of a rational `w` within relative `δ` of a rational `v`, and `v` lies within any
`ε > 0` of the true value: `δ = 0` is the correctly rounded result (ties aside), the claim for
every function whose correct rounding is established; `atan2` and `**` state their proven
bound instead (R-17-MATH-15). The true value is known by its cuts: `Above q` certifies
`value > q`, `Below q` certifies `value < q`, both defined below from the exponential's and the
sine's and cosine's series by exact rational arithmetic (no real numbers, no Mathlib).

The evidence (R-17-MATH-15): `verification/tools/crmath/evidence/report.md` — every binary32
one-argument kernel on all 2^32 inputs, binary64 on the published hard cases and random sweeps,
two-argument functions sampled — for the kernel sources whose SHA-256 is `kernelVersion`
below; `kernel_version.py --check` (a `ci.bat` gate) fails when a kernel changes without the
evidence being regenerated, and when `kernelVersion` is not the recorded combined hash
(`kernel_version.py --write` re-pins it).

What is derived (theorems, no further trust): the cuts of `exp` are ordered (`exp_compat`) and
monotone (`expBelow_mono`), so are those of `ln` and `**` (`ln_compat`, `pow_compat`); the
rounding error of `rnd` (`rval_err`) and the encoding round trip (`keyVal_rkey`); and the margin
of `Math.power` (`pow_margin`): under its `require` (R-17-MATH-11, the clause of S4i/S4k) the
binary64 `x ** y` is finite and not negative.
-/
import Featherweight.Eval
import Featherweight.IeeeSound

namespace Core.MathAxioms

open Core Core.IeeeSound

/-- The kernel sources the axioms vouch for: the SHA-256 (`kernel_version.py`, group
`combined`) of `standard_source/Math/{math,trig_kernels,atan_kernels,exp_kernels,log_kernels,
cbrt_kernel}.brava` and `llvm_compiler/Runtime/{realmath32,realtrig32,realpow,realpowslow}.brava`,
as recorded in `verification/tools/crmath/evidence/kernel_versions.json`. -/
def kernelVersion : String := "81456deedd5597fad1bf9d6f4a73939647e48332ce39e4b9f688bd479b77939c"

/-! ## Exact values -/

/-- The exact value of a finite float, a rational (its units of `2^-1074`). -/
def toQ (a : UInt64) : Rat := (keyVal (fltKey a) : Rat) / (unitScale : Rat)

/-- A finite argument of the format: not NaN, not ±∞, on the format's grid. -/
def FinArg (f : Fmt) (a : UInt64) : Prop := fnan? a = false ∧ finf? a = false ∧ onGrid f a = true

/-- `w` lies within relative `δ` of `v`. -/
def Near (δ v w : Rat) : Prop :=
  if 0 ≤ v then v - δ * v ≤ w ∧ w ≤ v + δ * v else v + δ * v ≤ w ∧ w ≤ v - δ * v

/-- The result `r` (its key) is the rounding to `f`, once, of a rational within relative `δ` of
a value known by its cuts `Above` (`value > q`) and `Below` (`value < q`), the value approached
within every `ε > 0`. With `δ = 0` it is the correctly rounded value (ties aside). -/
def RoundsWithin (f : Fmt) (δ : Rat) (Above Below : Rat → Prop) (r : UInt64) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ v w : Rat, Above (v - ε) ∧ Below (v + ε) ∧ Near δ v w ∧
    fltKey r = rkey f (w * (unitScale : Rat))

/-! ## The exponential

`e^t = 1 + t (1 + t/2 (1 + t/3 (…)))`. `horn t k d top` is the scheme from level `k`, `d` levels
deep, the innermost value replaced by `top`. For `t ≥ 0`, `top = 1` cuts the series below its
sum; `top = (n+1)/(n+1-t)` (when `t < n+1`) bounds the tail above, since from level `n` on each
term is at most `t/(n+1)` times the previous one. For `t < 0`, `e^t = 1 / e^-t`. -/

/-- The exponential's Horner scheme, cut. -/
def horn (t : Rat) : Nat → Nat → Rat → Rat
  | _, 0, top => top
  | k, d + 1, top => 1 + t / ((k + 1 : Nat) : Rat) * horn t (k + 1) d top

/-- The tail bound at level `n`. -/
def tailB (t : Rat) (n : Nat) : Rat := ((n + 1 : Nat) : Rat) / (((n + 1 : Nat) : Rat) - t)

/-- A lower bound of `e^t`. -/
def expLo (t : Rat) (n : Nat) : Rat :=
  if 0 ≤ t then horn t 0 n 1
  else if -t < ((n + 1 : Nat) : Rat) then 1 / horn (-t) 0 n (tailB (-t) n) else 0

/-- An upper bound of `e^t`, valid when `t < n + 1` for `t ≥ 0` (`expHiOk`). -/
def expHi (t : Rat) (n : Nat) : Rat :=
  if 0 ≤ t then horn t 0 n (tailB t n) else 1 / horn (-t) 0 n 1

/-- `expHi t n` is a valid upper bound. -/
def expHiOk (t : Rat) (n : Nat) : Prop := 0 ≤ t → t < ((n + 1 : Nat) : Rat)

/-- Certified `e^t > q`. -/
def ExpAbove (t q : Rat) : Prop := ∃ n, q < expLo t n

/-- Certified `e^t < q`. -/
def ExpBelow (t q : Rat) : Prop := ∃ n, expHiOk t n ∧ expHi t n < q

/-! ### Facts about the scheme -/

theorem rdiv_le_iff {a b c : Rat} (hb : 0 < b) : a / b ≤ c ↔ a ≤ c * b := by
  constructor
  · intro h; exact Rat.not_lt.1 (fun h' => Rat.not_lt.2 h ((Rat.lt_div_iff hb).2 h'))
  · intro h; exact Rat.not_lt.1 (fun h' => Rat.not_lt.2 h ((Rat.lt_div_iff hb).1 h'))

theorem rle_div_iff {a b c : Rat} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  constructor
  · intro h; exact Rat.not_lt.1 (fun h' => Rat.not_lt.2 h ((Rat.div_lt_iff hc).2 h'))
  · intro h; exact Rat.not_lt.1 (fun h' => Rat.not_lt.2 h ((Rat.div_lt_iff hc).1 h'))

theorem rdiv_le_div_iff {a b c d : Rat} (hb : 0 < b) (hd : 0 < d) : a / b ≤ c / d ↔ a * d ≤ c * b := by
  rw [rle_div_iff hd]
  have : a / b * d = a * d / b := by grind
  rw [this, rdiv_le_iff hb]

theorem natCast_succ_pos (k : Nat) : (0 : Rat) < ((k + 1 : Nat) : Rat) := by
  have : (0 : Nat) < k + 1 := Nat.succ_pos k
  exact Rat.natCast_lt_natCast.2 this

theorem div_nonneg_of {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := div_nonneg' ha hb

theorem mul_le_mul_nn {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    a * c ≤ b * d := by
  have e1 : a * c ≤ b * c := Rat.mul_le_mul_of_nonneg_right h1 hc
  have e2 : b * c ≤ b * d := Rat.mul_le_mul_of_nonneg_left h2 (Rat.le_trans ha h1)
  exact Rat.le_trans e1 e2

theorem horn_ge_one {t top : Rat} (ht : 0 ≤ t) (h1 : 1 ≤ top) : ∀ k d, 1 ≤ horn t k d top
  | _, 0 => by simpa [horn] using h1
  | k, d + 1 => by
      have ih := horn_ge_one ht h1 (k + 1) d
      have hq : 0 ≤ t / ((k + 1 : Nat) : Rat) := div_nonneg_of ht (natCast_succ_pos k)
      have : 0 ≤ t / ((k + 1 : Nat) : Rat) * horn t (k + 1) d top :=
        Rat.mul_nonneg hq (by grind)
      simp only [horn]; grind

theorem horn_mono_top {t a b : Rat} (ht : 0 ≤ t) (ha : 0 ≤ a) (hab : a ≤ b) :
    ∀ k d, horn t k d a ≤ horn t k d b
  | _, 0 => by simpa [horn] using hab
  | k, d + 1 => by
      have ih := horn_mono_top ht ha hab (k + 1) d
      have hq : 0 ≤ t / ((k + 1 : Nat) : Rat) := div_nonneg_of ht (natCast_succ_pos k)
      have := Rat.mul_le_mul_of_nonneg_left ih hq
      simp only [horn]; grind

theorem horn_nonneg {t top : Rat} (ht : 0 ≤ t) (h0 : 0 ≤ top) : ∀ k d, 0 ≤ horn t k d top
  | _, 0 => by simpa [horn] using h0
  | k, d + 1 => by
      have ih := horn_nonneg ht h0 (k + 1) d
      have hq : 0 ≤ t / ((k + 1 : Nat) : Rat) := div_nonneg_of ht (natCast_succ_pos k)
      have := Rat.mul_nonneg hq ih
      simp only [horn]; grind

theorem horn_mono_t {t t' top : Rat} (ht : 0 ≤ t) (htt : t ≤ t') (h0 : 0 ≤ top) :
    ∀ k d, horn t k d top ≤ horn t' k d top
  | _, 0 => by simp [horn]
  | k, d + 1 => by
      have ih := horn_mono_t ht htt h0 (k + 1) d
      have hk := natCast_succ_pos k
      have hq : t / ((k + 1 : Nat) : Rat) ≤ t' / ((k + 1 : Nat) : Rat) := div_le_div_r htt hk
      have hq0 : 0 ≤ t / ((k + 1 : Nat) : Rat) := div_nonneg_of ht hk
      have := mul_le_mul_nn hq ih hq0 (horn_nonneg ht h0 (k + 1) d)
      simp only [horn]; grind

/-- Splitting the scheme at a level. -/
theorem horn_split (t top : Rat) : ∀ k d e, horn t k (d + e) top = horn t k d (horn t (k + d) e top)
  | k, 0, e => by simp [horn]
  | k, d + 1, e => by
      rw [show d + 1 + e = (d + e) + 1 by omega]
      simp only [horn]
      rw [horn_split t top (k + 1) d e, show k + 1 + d = k + (d + 1) by omega]

/-- The tail bound decreases with the level. -/
theorem tailB_succ {t : Rat} (ht : 0 ≤ t) (k : Nat) (hk : t < ((k + 1 : Nat) : Rat)) :
    tailB t (k + 1) ≤ tailB t k := by
  unfold tailB
  have e1 : ((k + 1 + 1 : Nat) : Rat) = ((k + 1 : Nat) : Rat) + 1 := by push_cast; grind
  rw [e1]
  have hp : 0 < ((k + 1 : Nat) : Rat) - t := by grind
  have hp2 : 0 < ((k + 1 : Nat) : Rat) + 1 - t := by grind
  rw [rdiv_le_div_iff hp2 hp]
  grind

/-- The scheme cut with `1` from level `k` on stays below the tail bound at `k`. -/
theorem horn_tail {t : Rat} (ht : 0 ≤ t) : ∀ k d, t < ((k + 1 : Nat) : Rat) → horn t k d 1 ≤ tailB t k
  | k, 0, hk => by
      simp only [horn, tailB]
      have hp : 0 < ((k + 1 : Nat) : Rat) - t := by grind
      rw [rle_div_iff hp]; grind
  | k, d + 1, hk => by
      have hk1 : t < ((k + 1 + 1 : Nat) : Rat) := by
        have : ((k + 1 : Nat) : Rat) ≤ ((k + 1 + 1 : Nat) : Rat) :=
          Rat.natCast_le_natCast.2 (by omega)
        grind
      have ih := horn_tail ht (k + 1) d hk1
      have hs := tailB_succ ht k hk
      have hkp := natCast_succ_pos k
      have hq0 : 0 ≤ t / ((k + 1 : Nat) : Rat) := div_nonneg_of ht hkp
      have e1 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans ih hs) hq0
      have hp : 0 < ((k + 1 : Nat) : Rat) - t := by grind
      have hne : ((k + 1 : Nat) : Rat) ≠ 0 := Rat.ne_of_gt hkp
      have hne2 : ((k + 1 : Nat) : Rat) - t ≠ 0 := Rat.ne_of_gt hp
      have e2 : 1 + t / ((k + 1 : Nat) : Rat) * tailB t k = tailB t k := by
        unfold tailB; grind
      simp only [horn]; grind

theorem tailB_ge_one {t : Rat} (ht : 0 ≤ t) {n : Nat} (hn : t < ((n + 1 : Nat) : Rat)) : 1 ≤ tailB t n := by
  unfold tailB
  have hp : 0 < ((n + 1 : Nat) : Rat) - t := by grind
  rw [rle_div_iff hp]; grind

theorem tailB_mono {t t' : Rat} (htt : t ≤ t') {n : Nat} (hn : t' < ((n + 1 : Nat) : Rat)) :
    tailB t n ≤ tailB t' n := by
  unfold tailB
  have hp : 0 < ((n + 1 : Nat) : Rat) - t' := by grind
  have hp2 : 0 < ((n + 1 : Nat) : Rat) - t := by grind
  rw [rdiv_le_div_iff hp2 hp]
  have := natCast_succ_pos n
  have := Rat.mul_le_mul_of_nonneg_left (show ((n + 1 : Nat) : Rat) - t' ≤ ((n + 1 : Nat) : Rat) - t by grind)
    (Rat.le_of_lt this)
  grind

/-- A lower cut stays below an upper cut at the same `t ≥ 0`. -/
theorem lo_le_hi_pos {t : Rat} (ht : 0 ≤ t) (n m : Nat) (hm : t < ((m + 1 : Nat) : Rat)) :
    horn t 0 n 1 ≤ horn t 0 m (tailB t m) := by
  by_cases hnm : n ≤ m
  · obtain ⟨e, rfl⟩ : ∃ e, m = n + e := ⟨m - n, by omega⟩
    rw [horn_split t (tailB t (n + e)) 0 n e]
    apply horn_mono_top ht (by grind) _ 0 n
    exact horn_ge_one ht (tailB_ge_one ht hm) _ _
  · obtain ⟨e, rfl⟩ : ∃ e, n = m + e := ⟨n - m, by omega⟩
    rw [horn_split t 1 0 m e]
    apply horn_mono_top ht (horn_nonneg ht (by grind) _ _) _ 0 m
    simpa using horn_tail ht (0 + m) e (by simpa using hm)

theorem inv_le_inv_of {a b : Rat} (ha : 0 < a) (hab : a ≤ b) : 1 / b ≤ 1 / a := by
  have hb : 0 < b := by grind
  rw [rdiv_le_div_iff hb ha]; grind

theorem one_div_le_one {a : Rat} (ha : 1 ≤ a) : 1 / a ≤ 1 := by
  have : 0 < a := by grind
  rw [rdiv_le_iff this]; grind

theorem one_div_pos {a : Rat} (ha : 0 < a) : 0 < 1 / a := by
  rw [Rat.lt_div_iff ha]; grind

/-- **The exponential's cuts are ordered**: a lower cut at `t1` stays below an upper cut at
`t2 ≥ t1`. -/
theorem lo_le_hi {t1 t2 : Rat} (h : t1 ≤ t2) (n m : Nat) (hm : expHiOk t2 m) :
    expLo t1 n ≤ expHi t2 m := by
  unfold expLo expHi
  by_cases h1 : 0 ≤ t1
  · have h2 : 0 ≤ t2 := Rat.le_trans h1 h
    rw [if_pos h1, if_pos h2]
    exact Rat.le_trans (horn_mono_t h1 h (by grind) 0 n) (lo_le_hi_pos h2 n m (hm h2))
  · rw [if_neg h1]
    have hn1 : 0 < -t1 := by grind
    by_cases h2 : 0 ≤ t2
    · rw [if_pos h2]
      have hhi : 1 ≤ horn t2 0 m (tailB t2 m) := horn_ge_one h2 (tailB_ge_one h2 (hm h2)) 0 m
      split
      · rename_i hv
        have : 1 ≤ horn (-t1) 0 n (tailB (-t1) n) :=
          horn_ge_one (Rat.le_of_lt hn1) (tailB_ge_one (Rat.le_of_lt hn1) hv) 0 n
        exact Rat.le_trans (one_div_le_one this) hhi
      · grind
    · rw [if_neg h2]
      have hb : 1 ≤ horn (-t2) 0 m 1 := horn_ge_one (by grind) (by grind) 0 m
      split
      · rename_i hv
        apply inv_le_inv_of (by grind)
        exact Rat.le_trans (horn_mono_t (by grind) (show -t2 ≤ -t1 by grind) (by grind) 0 m)
          (lo_le_hi_pos (Rat.le_of_lt hn1) m n hv)
      · exact Rat.le_of_lt (one_div_pos (by grind))

theorem exp_compat {t1 t2 A B : Rat} (h : t1 ≤ t2) (ha : ExpAbove t1 A) (hb : ExpBelow t2 B) : A < B := by
  obtain ⟨n, hn⟩ := ha
  obtain ⟨m, hm, hm2⟩ := hb
  have := lo_le_hi h n m hm
  grind

theorem rlt_of_lt_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c := by grind

theorem expBelow_mono {t t' B : Rat} (h : t ≤ t') (hb : ExpBelow t' B) : ExpBelow t B := by
  obtain ⟨m, hm, hm2⟩ := hb
  have hok : expHiOk t m := fun ht => by have := hm (Rat.le_trans ht h); grind
  refine ⟨m, hok, ?_⟩
  unfold expHi at *
  by_cases h1 : 0 ≤ t
  · have h2 : 0 ≤ t' := Rat.le_trans h1 h
    rw [if_pos h1]; rw [if_pos h2] at hm2
    have hv := hm h2
    have hg : 1 ≤ tailB t m := tailB_ge_one h1 (hok h1)
    have e1 := horn_mono_top h1 (by grind) (tailB_mono h hv) 0 m
    have e2 := horn_mono_t h1 h (Rat.le_trans (by grind) (tailB_ge_one h2 hv)) 0 m
    grind
  · rw [if_neg h1]
    have hnt : 0 ≤ -t := by grind
    have hH : 1 ≤ horn (-t) 0 m 1 := horn_ge_one hnt (by grind) 0 m
    by_cases h2 : 0 ≤ t'
    · rw [if_pos h2] at hm2
      have := horn_ge_one h2 (tailB_ge_one h2 (hm h2)) 0 m
      have := one_div_le_one hH
      grind
    · rw [if_neg h2] at hm2
      have hnt' : 0 ≤ -t' := by grind
      have hH' : 1 ≤ horn (-t') 0 m 1 := horn_ge_one hnt' (by grind) 0 m
      have := inv_le_inv_of (rlt_of_lt_le (show (0 : Rat) < 1 by decide) hH')
        (horn_mono_t hnt' (show -t' ≤ -t by grind) (by grind) 0 m)
      grind

theorem expAbove_zero (t : Rat) : ExpAbove t 0 := by
  by_cases h : 0 ≤ t
  · exact ⟨0, by simp [expLo, h, horn]; decide⟩
  · refine ⟨(-t).floor.toNat, ?_⟩
    unfold expLo; rw [if_neg h]
    have hlt : -t < (((-t).floor.toNat + 1 : Nat) : Rat) := by
      have h1 := Rat.lt_floor_add_one (-t)
      have h0 : 0 ≤ (-t).floor := floor_nonneg (by grind)
      have : ((-t).floor : Rat) = (((-t).floor.toNat : Nat) : Rat) := by
        rw [show (((-t).floor.toNat : Nat) : Rat) = (((-t).floor.toNat : Int) : Rat) by norm_cast]
        congr 1; omega
      push_cast; grind
    rw [if_pos hlt]
    exact one_div_pos (rlt_of_lt_le (show (0 : Rat) < 1 by decide)
      (horn_ge_one (by grind) (tailB_ge_one (by grind) hlt) 0 _))

/-! ## The logarithm and the power, through the exponential -/

/-- Certified `ln x > q`: `e^q < x`. -/
def LnAbove (x q : Rat) : Prop := ExpBelow q x
/-- Certified `ln x < q`: `e^q > x`. -/
def LnBelow (x q : Rat) : Prop := ExpAbove q x

theorem ln_compat {x s1 s2 : Rat} (h1 : LnAbove x s1) (h2 : LnBelow x s2) : s1 < s2 := by
  by_cases h : s2 ≤ s1
  · have := exp_compat h h2 h1; grind
  · grind

/-- Certified `x^y > q` (`x ≥ 0`; `x^y = e^(y ln x)` for `x > 0`, `0^y = 0` for `y > 0`). -/
def PowAbove (x y q : Rat) : Prop :=
  if x = 0 then q < 0 else
  ∃ s, (0 < y ∧ LnAbove x s ∧ ExpAbove (y * s) q) ∨ (y < 0 ∧ LnBelow x s ∧ ExpAbove (y * s) q) ∨
    (y = 0 ∧ q < 1)
/-- Certified `x^y < q`. -/
def PowBelow (x y q : Rat) : Prop :=
  if x = 0 then 0 < q else
  ∃ s, (0 < y ∧ LnBelow x s ∧ ExpBelow (y * s) q) ∨ (y < 0 ∧ LnAbove x s ∧ ExpBelow (y * s) q) ∨
    (y = 0 ∧ 1 < q)

theorem pow_compat {x y A B : Rat} (ha : PowAbove x y A) (hb : PowBelow x y B) : A < B := by
  unfold PowAbove PowBelow at *
  by_cases hx : x = 0
  · rw [if_pos hx] at ha hb; grind
  · rw [if_neg hx] at ha hb
    obtain ⟨s1, h1⟩ := ha
    obtain ⟨s2, h2⟩ := hb
    rcases h1 with ⟨hy, l1, e1⟩ | ⟨hy, l1, e1⟩ | ⟨hy, e1⟩ <;>
    rcases h2 with ⟨hy', l2, e2⟩ | ⟨hy', l2, e2⟩ | ⟨hy', e2⟩
    all_goals (try grind)
    · have hs := ln_compat l1 l2
      exact exp_compat (Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hs) (Rat.le_of_lt hy)) e1 e2
    · have hs := ln_compat l2 l1
      have : y * s1 ≤ y * s2 := by
        have := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hs) (show 0 ≤ -y by grind)
        grind
      exact exp_compat this e1 e2

/-! ## Rounding: its error and the encoding of its result -/

/-- The value `rkey` encodes, as a signed number of units (`keyVal_rkey`). -/
def rval (f : Fmt) (r : Rat) : Int := if 0 ≤ r then (rnd f r : Int) else -(rnd f (-r) : Int)

theorem rne_bounds {z : Rat} (hz : 0 ≤ z) : z - 1 ≤ (rne z : Rat) ∧ (rne z : Rat) ≤ z + 1 := by
  have hb := rneI_bounds z
  have h0 := floor_nonneg hz
  have h1 := Rat.floor_le z
  have h2 := Rat.lt_floor_add_one z
  have e : ((rne z : Nat) : Rat) = ((rneI z : Int) : Rat) := by
    rw [rne_eq]
    rw [show (((rneI z).toNat : Nat) : Rat) = (((rneI z).toNat : Int) : Rat) by norm_cast]
    congr 1; omega
  rw [e]
  have l1 : ((z.floor : Int) : Rat) ≤ ((rneI z : Int) : Rat) := Rat.intCast_le_intCast.2 hb.1
  have l2 : ((rneI z : Int) : Rat) ≤ ((z.floor + 1 : Int) : Rat) := Rat.intCast_le_intCast.2 hb.2
  push_cast at l2
  constructor <;> grind

theorem pow2_pos (k : Nat) : (0 : Rat) < (2 : Rat) ^ k := two_pow_pos k

theorem two_pow_cast (n : Nat) : (2 : Rat) ^ n = ((2 ^ n : Nat) : Rat) := (Rat.natCast_pow 2 n).symm

theorem two_pow_add (a b : Nat) : (2 : Rat) ^ a * (2 : Rat) ^ b = (2 : Rat) ^ (a + b) := by
  rw [two_pow_cast, two_pow_cast, two_pow_cast, ← Rat.natCast_mul, Nat.pow_add]

theorem two_pow_le {a b : Nat} (h : a ≤ b) : (2 : Rat) ^ a ≤ (2 : Rat) ^ b := by
  rw [two_pow_cast, two_pow_cast]; exact Rat.natCast_le_natCast.2 (Nat.pow_le_pow_right (by decide) h)

/-- The quantum of the rounding of `x ≥ 0` is at most the subnormal quantum plus `2x / 2^prec`. -/
theorem quantum_le (f : Fmt) {x : Rat} (hx : 0 ≤ x) :
    (2 : Rat) ^ qexp f x ≤ (2 : Rat) ^ f.qmin + 2 * x / (2 : Rat) ^ f.prec := by
  have hp := pow2_pos f.prec
  have hq := pow2_pos f.qmin
  have hxx : 0 ≤ 2 * x / (2 : Rat) ^ f.prec := div_nonneg' (by grind) hp
  unfold qexp
  by_cases h : f.qmin ≥ Nat.log2 x.floor.toNat + 1 - f.prec
  · rw [Nat.max_eq_left h]; grind
  · rw [Nat.max_eq_right (by omega)]
    have hpr := prec_pos f
    have hn : 1 ≤ x.floor.toNat := by
      rcases Nat.eq_zero_or_pos x.floor.toNat with h0 | h0
      · rw [h0, Nat.log2_zero] at h; omega
      · omega
    have hl := two_pow_log_le hn
    have e : (2 : Rat) ^ (Nat.log2 x.floor.toNat + 1 - f.prec) * (2 : Rat) ^ f.prec
        = 2 * ((2 ^ (Nat.log2 x.floor.toNat) : Nat) : Rat) := by
      rw [two_pow_add, show Nat.log2 x.floor.toNat + 1 - f.prec + f.prec = Nat.log2 x.floor.toNat + 1 by omega,
        Rat.pow_succ, two_pow_cast]; grind
    have : (2 : Rat) ^ (Nat.log2 x.floor.toNat + 1 - f.prec) ≤ 2 * x / (2 : Rat) ^ f.prec := by
      rw [rle_div_iff hp, e]; grind
    grind

/-- **The rounding error**: `rnd f x` lies within one quantum of `x ≥ 0`. -/
theorem rnd_err (f : Fmt) {x : Rat} (hx : 0 ≤ x) :
    x - ((2 : Rat) ^ f.qmin + 2 * x / (2 : Rat) ^ f.prec) ≤ (rnd f x : Rat) ∧
      (rnd f x : Rat) ≤ x + ((2 : Rat) ^ f.qmin + 2 * x / (2 : Rat) ^ f.prec) := by
  have hq := quantum_le f hx
  have hk := pow2_pos (qexp f x)
  have hz : 0 ≤ x / (2 : Rat) ^ qexp f x := div_nonneg' hx hk
  have hb := rne_bounds hz
  have e : ((rnd f x : Nat) : Rat) = (rne (x / (2 : Rat) ^ qexp f x) : Rat) * (2 : Rat) ^ qexp f x := by
    unfold rnd; push_cast; rfl
  rw [e]
  have hne : (2 : Rat) ^ qexp f x ≠ 0 := Rat.ne_of_gt hk
  have m1 := Rat.mul_le_mul_of_nonneg_right hb.1 (Rat.le_of_lt hk)
  have m2 := Rat.mul_le_mul_of_nonneg_right hb.2 (Rat.le_of_lt hk)
  have e2 : x / (2 : Rat) ^ qexp f x * (2 : Rat) ^ qexp f x = x := Rat.div_mul_cancel hne
  constructor <;> grind

/-- A rounded value is `m · 2^k` with at most `prec` significant bits (`m ≤ 2^prec`). -/
theorem rnd_grid (f : Fmt) {x : Rat} (hx : 0 ≤ x) : ∃ m k, m ≤ 2 ^ f.prec ∧ rnd f x = m * 2 ^ k := by
  refine ⟨rne (x / (2 : Rat) ^ qexp f x), qexp f x, ?_, rfl⟩
  have hk := pow2_pos (qexp f x)
  have hlt := lt_two_pow_log hx
  have hle : Nat.log2 x.floor.toNat + 1 ≤ qexp f x + f.prec := by unfold qexp; omega
  have hpow : ((2 ^ (Nat.log2 x.floor.toNat + 1) : Nat) : Rat) ≤ (2 : Rat) ^ qexp f x * (2 : Rat) ^ f.prec := by
    rw [two_pow_add, ← two_pow_cast]; exact two_pow_le hle
  have hz : x / (2 : Rat) ^ qexp f x < (2 : Rat) ^ f.prec := by
    rw [Rat.div_lt_iff hk]; grind
  have hb := rneI_bounds (x / (2 : Rat) ^ qexp f x)
  have hfl : (x / (2 : Rat) ^ qexp f x).floor < ((2 ^ f.prec : Nat) : Int) := by
    have := Rat.floor_le (x / (2 : Rat) ^ qexp f x)
    have h3 : (((x / (2 : Rat) ^ qexp f x).floor : Int) : Rat) < (((2 ^ f.prec : Nat) : Int) : Rat) := by
      push_cast; grind
    exact Rat.intCast_lt_intCast.1 h3
  rw [rne_eq]
  generalize 2 ^ f.prec = P at *
  omega

/-- **The encoding round trip**: a value of at most 53 significant bits is decoded to itself. -/
theorem units_encMag {m k : Nat} (hm : m ≤ 2 ^ 53) : units (encMag (m * 2 ^ k)) = m * 2 ^ k := by
  generalize hu : m * 2 ^ k = u
  by_cases hu0 : u = 0
  · subst hu0; rfl
  have hL1 : 2 ^ (Nat.log2 u) ≤ u := Nat.log2_self_le hu0
  have hL2 : u < 2 ^ (Nat.log2 u + 1) := Nat.lt_log2_self
  by_cases hs : Nat.log2 u ≤ 52
  · have hlt : u < 2 ^ 53 := Nat.lt_of_lt_of_le hL2 (Nat.pow_le_pow_right (by decide) (by omega))
    unfold encMag; simp only [Nat.sub_eq_zero_of_le hs, Nat.zero_mul, Nat.pow_zero, Nat.div_one, Nat.zero_add]
    unfold units
    split
    · omega
    · have : u / 2 ^ 52 = 1 := by omega
      rw [this]; simp; omega
  · have hs1 : 1 ≤ Nat.log2 u - 52 := by omega
    generalize hsd : Nat.log2 u - 52 = s at *
    have hLs : Nat.log2 u = s + 52 := by omega
    rw [hLs] at hL1 hL2
    have hdvd : 2 ^ s ∣ u := by
      have hub : u ≤ 2 ^ (53 + k) := by
        rw [← hu, Nat.pow_add]; exact Nat.mul_le_mul_right _ hm
      by_cases hsk : s ≤ k
      · rw [← hu]; exact Nat.dvd_trans (Nat.pow_dvd_pow 2 hsk) (Nat.dvd_mul_left _ m)
      · have h1 : 2 ^ (s + 52) ≤ 2 ^ (53 + k) := Nat.le_trans hL1 hub
        have h2 : s + 52 ≤ 53 + k := (Nat.pow_le_pow_iff_right (by decide)).1 h1
        have hm2 : m = 2 ^ 53 := by
          rcases Nat.lt_or_eq_of_le hm with hlt | heq
          · exfalso
            have h3 : u < 2 ^ (53 + k) := by
              rw [← hu, Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos k)
            have h4 : 2 ^ (s + 52) < 2 ^ (53 + k) := Nat.lt_of_le_of_lt hL1 h3
            have := (Nat.pow_lt_pow_iff_right (by decide)).1 h4
            omega
          · exact heq
        rw [← hu, hm2, ← Nat.pow_add]
        exact Nat.pow_dvd_pow 2 (by omega)
    obtain ⟨q, hq⟩ := hdvd
    have hsp := Nat.two_pow_pos s
    have hq1 : 2 ^ 52 ≤ q := by
      have h5 : 2 ^ 52 * 2 ^ s ≤ q * 2 ^ s := by
        rw [← Nat.pow_add, Nat.add_comm, Nat.mul_comm q, ← hq]; exact hL1
      exact Nat.le_of_mul_le_mul_right h5 hsp
    have hq2 : q < 2 ^ 53 := by
      have h5 : q * 2 ^ s < 2 ^ 53 * 2 ^ s := by
        rw [← Nat.pow_add, Nat.mul_comm q, ← hq, Nat.add_comm]
        rw [show s + 52 + 1 = s + 53 by omega] at hL2; exact hL2
      exact Nat.lt_of_mul_lt_mul_right h5
    have hdiv : u / 2 ^ s = q := by rw [hq, Nat.mul_div_cancel_left _ hsp]
    have henc : encMag u = s * 2 ^ 52 + q := by
      simp only [encMag, hLs, show s + 52 - 52 = s by omega, hdiv]
    rw [henc]
    unfold units
    have e1 : (s * 2 ^ 52 + q) / 2 ^ 52 = s + 1 := by omega
    have e2 : (s * 2 ^ 52 + q) % 2 ^ 52 = q - 2 ^ 52 := by omega
    rw [e1, e2, if_neg (by omega), show 2 ^ 52 + (q - 2 ^ 52) = q by omega, show s + 1 - 1 = s by omega, hq,
      Nat.mul_comm]

theorem prec_le (f : Fmt) : f.prec ≤ 53 := by cases f <;> decide

/-- The key of a finite rounded value decodes to the rounded value. -/
theorem keyVal_posKey (f : Fmt) {x : Rat} (hx : 0 ≤ x) (hov : rnd f x < f.ovf) :
    keyVal (posKey f (rnd f x)) = (rnd f x : Int) := by
  obtain ⟨m, k, hm, he⟩ := rnd_grid f hx
  have hm53 : m ≤ 2 ^ 53 := Nat.le_trans hm (Nat.pow_le_pow_right (by decide) (prec_le f))
  unfold posKey; rw [if_neg (by omega)]
  unfold keyVal; rw [if_pos (by omega)]
  simp only [Int.toNat_natCast]
  rw [he, units_encMag hm53]

/-- **`rkey` encodes `rval`** when the rounded magnitude is finite. -/
theorem keyVal_rkey (f : Fmt) {r : Rat} (hov : (if 0 ≤ r then rnd f r else rnd f (-r)) < f.ovf) :
    keyVal (rkey f r) = rval f r := by
  unfold rkey rval
  by_cases h : 0 ≤ r
  · rw [if_pos h] at hov ⊢; rw [if_pos h]; exact keyVal_posKey f h hov
  · rw [if_neg h] at hov ⊢; rw [if_neg h, keyVal_neg, keyVal_posKey f (by grind) hov]

/-! ## The other functions' cuts

The sine and cosine by their series: from the term `m` on, the terms alternate in sign and do
not grow (`x² ≤ (2m+2)(2m+3)`, resp. `(2m+1)(2m+2)`), so the value lies between the partial
sums of `m` and `m + 1` terms (Leibniz). Every other function by its inverse or its quotient,
the constants `π/2` and `π` by the sign of the cosine and the sine on `(1, 2)` and `(3, 4)`.
-/

/-- `n!`. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- The sine's series, `m` terms. -/
def sinP (x : Rat) : Nat → Rat
  | 0 => 0
  | m + 1 => sinP x m + (-1) ^ m * x ^ (2 * m + 1) / ((fact (2 * m + 1) : Nat) : Rat)

/-- The cosine's series, `m` terms. -/
def cosP (x : Rat) : Nat → Rat
  | 0 => 0
  | m + 1 => cosP x m + (-1) ^ m * x ^ (2 * m) / ((fact (2 * m) : Nat) : Rat)

/-- Certified `sin x > q`. -/
def SinAbove (x q : Rat) : Prop :=
  ∃ m, x * x ≤ (((2 * m + 2) * (2 * m + 3) : Nat) : Rat) ∧ q < sinP x m ∧ q < sinP x (m + 1)
/-- Certified `sin x < q`. -/
def SinBelow (x q : Rat) : Prop :=
  ∃ m, x * x ≤ (((2 * m + 2) * (2 * m + 3) : Nat) : Rat) ∧ sinP x m < q ∧ sinP x (m + 1) < q
/-- Certified `cos x > q`. -/
def CosAbove (x q : Rat) : Prop :=
  ∃ m, x * x ≤ (((2 * m + 1) * (2 * m + 2) : Nat) : Rat) ∧ q < cosP x m ∧ q < cosP x (m + 1)
/-- Certified `cos x < q`. -/
def CosBelow (x q : Rat) : Prop :=
  ∃ m, x * x ≤ (((2 * m + 1) * (2 * m + 2) : Nat) : Rat) ∧ cosP x m < q ∧ cosP x (m + 1) < q

/-- Certified `tan x > q`, from a box `(a, b) × (c, d)` holding `(sin x, cos x)` with `c > 0`:
`s / k` over the box is least at a corner. -/
def TanAbove (x q : Rat) : Prop :=
  ∃ a b c d, SinAbove x a ∧ SinBelow x b ∧ CosAbove x c ∧ CosBelow x d ∧ 0 < c ∧
    q < a / c ∧ q < a / d ∧ q < b / c ∧ q < b / d
/-- Certified `tan x < q`. -/
def TanBelow (x q : Rat) : Prop :=
  ∃ a b c d, SinAbove x a ∧ SinBelow x b ∧ CosAbove x c ∧ CosBelow x d ∧ 0 < c ∧
    a / c < q ∧ a / d < q ∧ b / c < q ∧ b / d < q

/-- Certified `π/2 > q`: the cosine is positive on `[0, π/2)` and not on `[π/2, 2]`. -/
def HalfPiAbove (q : Rat) : Prop := q ≤ 1 ∨ (q < 2 ∧ CosAbove q 0)
/-- Certified `π/2 < q`. -/
def HalfPiBelow (q : Rat) : Prop := 2 ≤ q ∨ (1 < q ∧ CosBelow q 0)
/-- Certified `π > q`: the sine is positive on `(0, π)` and negative on `(π, 4]`. -/
def PiAbove (q : Rat) : Prop := q ≤ 3 ∨ (q < 4 ∧ SinAbove q 0)
/-- Certified `π < q`. -/
def PiBelow (q : Rat) : Prop := 4 ≤ q ∨ (3 < q ∧ SinBelow q 0)

/-- Certified `asin x > q` (`asin` increases from `-π/2` to `π/2`, `sin` its inverse there). -/
def AsinAbove (x q : Rat) : Prop :=
  HalfPiBelow (-q) ∨ (HalfPiAbove q ∧ HalfPiAbove (-q) ∧ SinBelow q x)
/-- Certified `asin x < q`. -/
def AsinBelow (x q : Rat) : Prop :=
  HalfPiBelow q ∨ (HalfPiAbove q ∧ HalfPiAbove (-q) ∧ SinAbove q x)
/-- Certified `acos x > q` (`acos` decreases from `π` to `0`, `cos` its inverse there). -/
def AcosAbove (x q : Rat) : Prop := q < 0 ∨ (0 ≤ q ∧ PiAbove q ∧ CosAbove q x)
/-- Certified `acos x < q`. -/
def AcosBelow (x q : Rat) : Prop := PiBelow q ∨ (0 < q ∧ PiAbove q ∧ CosBelow q x)
/-- Certified `atan x > q` (`atan` increases from `-π/2` to `π/2`, `tan` its inverse there). -/
def AtanAbove (x q : Rat) : Prop :=
  HalfPiBelow (-q) ∨ (HalfPiAbove q ∧ HalfPiAbove (-q) ∧ TanBelow q x)
/-- Certified `atan x < q`. -/
def AtanBelow (x q : Rat) : Prop :=
  HalfPiBelow q ∨ (HalfPiAbove q ∧ HalfPiAbove (-q) ∧ TanAbove q x)

/-- Certified `atan2(y, x) > q`: the angle of `(x, y)` in `(-π, π]`, `atan2(0, 0) = 0`
(R-17-MATH-5, R-17-MATH-10). -/
def Atan2Above (y x q : Rat) : Prop :=
  if 0 < x then AtanAbove (y / x) q
  else if x < 0 then
    (if 0 ≤ y then ∃ r, AtanAbove (y / x) r ∧ PiAbove (q - r)
     else ∃ r, AtanAbove (y / x) r ∧ PiBelow (r - q))
  else if 0 < y then HalfPiAbove q else if y < 0 then HalfPiBelow (-q) else q < 0
/-- Certified `atan2(y, x) < q`. -/
def Atan2Below (y x q : Rat) : Prop :=
  if 0 < x then AtanBelow (y / x) q
  else if x < 0 then
    (if 0 ≤ y then ∃ r, AtanBelow (y / x) r ∧ PiBelow (q - r)
     else ∃ r, AtanBelow (y / x) r ∧ PiAbove (r - q))
  else if 0 < y then HalfPiBelow q else if y < 0 then HalfPiAbove (-q) else 0 < q

/-- Certified `log_b x > q` (`x > 0`, `b > 1`): `x > b^q`, i.e. `x^den > b^num`. -/
def LogBAbove (b x q : Rat) : Prop := b ^ q.num < x ^ q.den
/-- Certified `log_b x < q`. -/
def LogBBelow (b x q : Rat) : Prop := x ^ q.den < b ^ q.num

/-- Certified `cbrt x > q`. -/
def CbrtAbove (x q : Rat) : Prop := q * q * q < x
/-- Certified `cbrt x < q`. -/
def CbrtBelow (x q : Rat) : Prop := x < q * q * q

/-! ## The kernels

Each is the function the named Brava code computes at the format `f` (binary32: the runtime's
`real_*32` kernels, `llvm_compiler/Runtime/realmath32.brava`, `realtrig32.brava`; binary64:
`standard_source/Math/*_kernels.brava` through `math.brava`), applied to an argument's bits. Opaque:
nothing is known of them but the axioms below. `**`'s kernels are `powKernel` (`Eval`). -/

opaque sinKernel : Fmt → UInt64 → UInt64
opaque cosKernel : Fmt → UInt64 → UInt64
opaque tanKernel : Fmt → UInt64 → UInt64
opaque asinKernel : Fmt → UInt64 → UInt64
opaque acosKernel : Fmt → UInt64 → UInt64
opaque atanKernel : Fmt → UInt64 → UInt64
opaque atan2Kernel : Fmt → UInt64 → UInt64 → UInt64
opaque expKernel : Fmt → UInt64 → UInt64
opaque lnKernel : Fmt → UInt64 → UInt64
opaque log2Kernel : Fmt → UInt64 → UInt64
opaque log10Kernel : Fmt → UInt64 → UInt64
opaque cbrtKernel : Fmt → UInt64 → UInt64

/-- The binary64 value of `1.5707963267948966`, tan's bound (R-17-MATH-4). -/
def tanBound : Rat := 7074237752028440 / 4503599627370496
/-- exp's argument bound: binary32 `88.72283172607421875` (the largest whose exp is finite),
binary64 `709.782712893384` (exp's `require`). -/
def expBound : Fmt → Rat
  | .single => 5814540 / 65536
  | .double => 6243314768165359 / 8796093022208
/-- atan2's proven bound (R-17-MATH-15): binary32 `2^-100`, binary64 `2^-236`. -/
def atan2Delta : Fmt → Rat
  | .single => 1 / 2 ^ 100
  | .double => 1 / 2 ^ 236
/-- `**`'s proven bound (R-17-MATH-15): `2^-140`, the slow path's. -/
def powDelta : Rat := 1 / 2 ^ 140

/-! ## The axioms: the trusted base (R-17-MATH-15)

Correctly rounded (`δ = 0`): `sin`, `cos`, `tan`, `asin`, `acos`, `atan`, `exp`, `ln`, `log2`,
`log10`, `cbrt`, at both formats, on their domains. Within a stated bound: `atan2`
(`atan2Delta`) and `**` (`powDelta`). These are the only facts the library trusts; every other
fact of `Featherweight` is a theorem from Lean's standard axioms. -/

axiom sin_correctly_rounded (f : Fmt) (a : UInt64) (h : FinArg f a) :
  RoundsWithin f 0 (SinAbove (toQ a)) (SinBelow (toQ a)) (sinKernel f a)
axiom cos_correctly_rounded (f : Fmt) (a : UInt64) (h : FinArg f a) :
  RoundsWithin f 0 (CosAbove (toQ a)) (CosBelow (toQ a)) (cosKernel f a)
axiom tan_correctly_rounded (f : Fmt) (a : UInt64) (h : FinArg f a)
    (hd : -tanBound ≤ toQ a ∧ toQ a ≤ tanBound) :
  RoundsWithin f 0 (TanAbove (toQ a)) (TanBelow (toQ a)) (tanKernel f a)
axiom asin_correctly_rounded (f : Fmt) (a : UInt64) (h : FinArg f a) (hd : -1 ≤ toQ a ∧ toQ a ≤ 1) :
  RoundsWithin f 0 (AsinAbove (toQ a)) (AsinBelow (toQ a)) (asinKernel f a)
axiom acos_correctly_rounded (f : Fmt) (a : UInt64) (h : FinArg f a) (hd : -1 ≤ toQ a ∧ toQ a ≤ 1) :
  RoundsWithin f 0 (AcosAbove (toQ a)) (AcosBelow (toQ a)) (acosKernel f a)
axiom atan_correctly_rounded (f : Fmt) (a : UInt64) (h : FinArg f a) :
  RoundsWithin f 0 (AtanAbove (toQ a)) (AtanBelow (toQ a)) (atanKernel f a)
axiom atan2_within_bound (f : Fmt) (b a : UInt64) (hb : FinArg f b) (ha : FinArg f a) :
  RoundsWithin f (atan2Delta f) (Atan2Above (toQ b) (toQ a)) (Atan2Below (toQ b) (toQ a))
    (atan2Kernel f b a)
axiom exp_correctly_rounded (f : Fmt) (a : UInt64) (h : FinArg f a) (hd : toQ a ≤ expBound f) :
  RoundsWithin f 0 (ExpAbove (toQ a)) (ExpBelow (toQ a)) (expKernel f a)
axiom ln_correctly_rounded (f : Fmt) (a : UInt64) (h : FinArg f a) (hd : 0 < toQ a) :
  RoundsWithin f 0 (LnAbove (toQ a)) (LnBelow (toQ a)) (lnKernel f a)
axiom log2_correctly_rounded (f : Fmt) (a : UInt64) (h : FinArg f a) (hd : 0 < toQ a) :
  RoundsWithin f 0 (LogBAbove 2 (toQ a)) (LogBBelow 2 (toQ a)) (log2Kernel f a)
axiom log10_correctly_rounded (f : Fmt) (a : UInt64) (h : FinArg f a) (hd : 0 < toQ a) :
  RoundsWithin f 0 (LogBAbove 10 (toQ a)) (LogBBelow 10 (toQ a)) (log10Kernel f a)
axiom cbrt_correctly_rounded (f : Fmt) (a : UInt64) (h : FinArg f a) :
  RoundsWithin f 0 (CbrtAbove (toQ a)) (CbrtBelow (toQ a)) (cbrtKernel f a)
axiom power_within_bound (f : Fmt) (a b : UInt64) (ha : FinArg f a) (hb : FinArg f b)
    (hd : 0 < toQ a ∨ (toQ a = 0 ∧ 0 < toQ b)) :
  RoundsWithin f powDelta (PowAbove (toQ a) (toQ b)) (PowBelow (toQ a) (toQ b)) (powKernel f a b)

/-- The axioms of the trusted base, by name (`Featherweight.Audit` checks that these and only
these, beside Lean's standard three, are used). -/
def names : List Lean.Name :=
  [``sin_correctly_rounded, ``cos_correctly_rounded, ``tan_correctly_rounded,
   ``asin_correctly_rounded, ``acos_correctly_rounded, ``atan_correctly_rounded,
   ``atan2_within_bound, ``exp_correctly_rounded, ``ln_correctly_rounded,
   ``log2_correctly_rounded, ``log10_correctly_rounded, ``cbrt_correctly_rounded,
   ``power_within_bound]

/-! ## Numeric certificates

The scheme `horn` at a rational `t = p / q`, computed on natural numbers (`hornN`, no
normalisation), so the kernel decides a comparison of its value by `decide +kernel` (big-number
arithmetic, no further axiom); `hornN_val` is its value. -/

/-- `horn (p/q) k d (a/b)` as the fraction `num / den`. -/
def hornN (p q : Nat) : Nat → Nat → Nat × Nat → Nat × Nat
  | _, 0, top => top
  | k, d + 1, top =>
    let r := hornN p q (k + 1) d top
    (q * (k + 1) * r.2 + p * r.1, q * (k + 1) * r.2)

theorem hornN_val (p q : Nat) (hq : 0 < q) : ∀ (k d a b : Nat), 0 < b →
    0 < (hornN p q k d (a, b)).2 ∧
      ((hornN p q k d (a, b)).1 : Rat) / ((hornN p q k d (a, b)).2 : Rat) = horn ((p : Rat) / q) k d ((a : Rat) / b)
  | k, 0, a, b, hb => by simp [hornN, horn, hb]
  | k, d + 1, a, b, hb => by
      obtain ⟨h1, h2⟩ := hornN_val p q hq (k + 1) d a b hb
      simp only [hornN, horn]
      generalize hornN p q (k + 1) d (a, b) = r at *
      obtain ⟨r1, r2⟩ := r
      simp only at h1 h2 ⊢
      refine ⟨Nat.mul_pos (Nat.mul_pos hq (Nat.succ_pos k)) h1, ?_⟩
      rw [← h2]
      have hq' : (q : Rat) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.1 hq)
      have hk' : ((k + 1 : Nat) : Rat) ≠ 0 := Rat.ne_of_gt (natCast_succ_pos k)
      have hr' : (r2 : Rat) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.1 h1)
      push_cast
      push_cast at hk'
      grind

/-- The largest binary64 value, in units: `(2^53 - 1) · 2^971 · 2^1074`. -/
@[irreducible] def maxU : Nat := (2 ^ 53 - 1) * 2 ^ 2045

theorem keyVal_max : keyVal (fltKey (fltMaxBits .double)) = (maxU : Int) := by decide +kernel

/-- `C* = 709.782712893383`: below `ln` of the largest binary64 value by `1.0e-12`. -/
def cStar : Rat := 709782712893383 / 1000000000000

/-- The bound the power's certificate stays under: the largest binary64 value less `10^-15` of it. -/
def powBnd : Rat := (maxU : Rat) / (unitScale : Rat) * (1 - 1 / 1000000000000000)

theorem unitScale_pos : (0 : Rat) < (unitScale : Rat) := by
  unfold unitScale; exact Rat.natCast_lt_natCast.2 (Nat.two_pow_pos _)

def nC : Nat := 2300

theorem cStar_chk :
    let r := hornN 709782712893383 1000000000000 0 nC ((nC + 1) * 1000000000000, (nC + 1) * 1000000000000 - 709782712893383)
    r.1 * unitScale * 1000000000000000 < maxU * 999999999999999 * r.2 := by decide +kernel

/-- **`e^C*` lies below the largest binary64 value** (by `10^-15` of it). -/
theorem expBelow_cStar : ExpBelow cStar powBnd := by
  refine ⟨nC, fun _ => by unfold cStar nC; push_cast; grind, ?_⟩
  unfold expHi; rw [if_pos (by unfold cStar; grind)]
  have hv := hornN_val 709782712893383 1000000000000 (by decide) 0 nC
    ((nC + 1) * 1000000000000) ((nC + 1) * 1000000000000 - 709782712893383) (by decide)
  have ht : tailB cStar nC = ((((nC + 1) * 1000000000000 : Nat) : Rat)) /
      (((nC + 1) * 1000000000000 - 709782712893383 : Nat) : Rat) := by
    unfold tailB cStar nC; push_cast; grind
  have hc : cStar = ((709782712893383 : Nat) : Rat) / ((1000000000000 : Nat) : Rat) := by
    unfold cStar; push_cast; rfl
  rw [ht, hc, ← hv.2]
  have hchk := cStar_chk
  simp only at hchk
  generalize hornN 709782712893383 1000000000000 0 nC _ = r at hv hchk
  obtain ⟨r1, r2⟩ := r
  simp only at hv hchk ⊢
  have hr2 : (0 : Rat) < (r2 : Rat) := by exact_mod_cast hv.1
  have hS := unitScale_pos
  unfold powBnd
  rw [Rat.div_lt_iff hr2]
  have h3 : ((r1 * unitScale * 1000000000000000 : Nat) : Rat) < ((maxU * 999999999999999 * r2 : Nat) : Rat) :=
    Rat.natCast_lt_natCast.2 hchk
  push_cast at h3
  have hne : (unitScale : Rat) ≠ 0 := Rat.ne_of_gt hS
  rw [show (maxU : Rat) / (unitScale : Rat) * (1 - 1 / 1000000000000000) * (r2 : Rat)
      = ((maxU : Rat) * 999999999999999 * (r2 : Rat)) / ((unitScale : Rat) * 1000000000000000) by grind]
  rw [Rat.lt_div_iff (by grind)]
  grind

def nL : Nat := 2500

theorem lnHi_chk : maxU * (hornN 710 1 0 nL (1, 1)).2 < unitScale * (hornN 710 1 0 nL (1, 1)).1 := by
  decide +kernel

theorem lnLo_chk : unitScale * (hornN 746 1 0 nL (1, 1)).2 < (hornN 746 1 0 nL (1, 1)).1 := by
  decide +kernel

/-- A finite binary64 value lies below `e^710`. -/
theorem lnBelow_710 {X : Rat} (hX : X ≤ (maxU : Rat) / (unitScale : Rat)) : LnBelow X 710 := by
  refine ⟨nL, ?_⟩
  unfold expLo; rw [if_pos (by decide)]
  have hv := hornN_val 710 1 (by decide) 0 nL 1 1 (by decide)
  have e : horn (710 : Rat) 0 nL 1 = horn (((710 : Nat) : Rat) / ((1 : Nat) : Rat)) 0 nL (((1 : Nat) : Rat) / ((1 : Nat) : Rat)) := by
    push_cast; rw [show ((710 : Rat) / 1) = 710 by grind, show ((1 : Rat) / 1) = 1 by grind]
  rw [e, ← hv.2]
  have hchk := lnHi_chk
  generalize hornN 710 1 0 nL (1, 1) = r at hv hchk
  obtain ⟨r1, r2⟩ := r
  simp only at hv hchk ⊢
  have hr2 : (0 : Rat) < (r2 : Rat) := by exact_mod_cast hv.1
  have hS := unitScale_pos
  have h3 : ((maxU * r2 : Nat) : Rat) < ((unitScale * r1 : Nat) : Rat) := Rat.natCast_lt_natCast.2 hchk
  push_cast at h3
  rw [Rat.lt_div_iff hr2]
  have : (maxU : Rat) / (unitScale : Rat) * (r2 : Rat) < (r1 : Rat) := by
    rw [show (maxU : Rat) / (unitScale : Rat) * (r2 : Rat) = ((maxU : Rat) * r2) / (unitScale : Rat) by grind,
      Rat.div_lt_iff hS]; grind
  have := Rat.mul_le_mul_of_nonneg_right hX (Rat.le_of_lt hr2)
  grind

/-- A positive binary64 value lies above `e^-746`. -/
theorem lnAbove_m746 {X : Rat} (hX : 1 / (unitScale : Rat) ≤ X) : LnAbove X (-746) := by
  refine ⟨nL, fun h => absurd h (by decide), ?_⟩
  unfold expHi; rw [if_neg (by decide)]
  have hv := hornN_val 746 1 (by decide) 0 nL 1 1 (by decide)
  have e : horn (-(-746) : Rat) 0 nL 1 = horn (((746 : Nat) : Rat) / ((1 : Nat) : Rat)) 0 nL (((1 : Nat) : Rat) / ((1 : Nat) : Rat)) := by
    push_cast; rw [show ((746 : Rat) / 1) = 746 by grind, show ((1 : Rat) / 1) = 1 by grind]; grind
  rw [e, ← hv.2]
  have hchk := lnLo_chk
  generalize hornN 746 1 0 nL (1, 1) = r at hv hchk
  obtain ⟨r1, r2⟩ := r
  simp only at hv hchk ⊢
  have hr2 : (0 : Rat) < (r2 : Rat) := by exact_mod_cast hv.1
  have hS := unitScale_pos
  have h3 : ((unitScale * r2 : Nat) : Rat) < ((r1 : Nat) : Rat) := Rat.natCast_lt_natCast.2 hchk
  push_cast at h3
  have hr1 : (0 : Rat) < (r1 : Rat) := by
    have := Rat.mul_pos hS hr2; grind
  have : 1 / ((r1 : Rat) / (r2 : Rat)) = (r2 : Rat) / r1 := by
    have : (r1 : Rat) ≠ 0 := Rat.ne_of_gt hr1
    have : (r2 : Rat) ≠ 0 := Rat.ne_of_gt hr2
    grind
  rw [this, Rat.div_lt_iff hr1]
  have h4 : 1 / (unitScale : Rat) * (r1 : Rat) ≤ X * r1 := Rat.mul_le_mul_of_nonneg_right hX (Rat.le_of_lt hr1)
  have h5 : (r2 : Rat) < 1 / (unitScale : Rat) * (r1 : Rat) := by
    rw [show 1 / (unitScale : Rat) * (r1 : Rat) = (r1 : Rat) / (unitScale : Rat) by grind, Rat.lt_div_iff hS]
    grind
  grind

/-! ## The margin of `Math.power` (R-17-MATH-11, R-17-MATH-15)

`power(base, exponent)` requires `base > 0.0` and (S4i, S4k)

    (exponent >= -1.0e305 and exponent <= 1.0e305 and exponent * ln(base) <= 709.78271289338) or
    (exponent > 1.0e305 and ln(base) <= 709.78271289338 / exponent) or
    (exponent < -1.0e305 and ln(base) >= 709.78271289338 / exponent)

(`PowGuard`, the core's evaluation of that clause: the order of floats is their keys', `mul`
and `quot` are `fltMul` and `fltDiv`). From the axioms of `ln` and `**`: `y · ln x` stays below
`C* = 709.782712893383` (two roundings of the clause and one of `ln`, each a relative `2^-52`
and an absolute `2^-1074` at most), `e^C*` below the largest binary64 value (`expBelow_cStar`),
so the exact `x^y` does, and its rounding within `**`'s bound is finite and not negative. -/

/-- `-1.0e305`, `1.0e305` and `709.78271289338`, as binary64 bits. -/
def gA : UInt64 := 18393327949555358138
def gB : UInt64 := 9169955912700582330
def gC : UInt64 := 4649454530587146700

/-- The power's clause, as the core evaluates it on the exponent `y` and `L = ln(base)`. -/
def PowGuard (y L : UInt64) : Prop :=
  (¬ fltKey y < fltKey gA ∧ fltKey y ≤ fltKey gB ∧ fltKey (fltMul .double y L) ≤ fltKey gC) ∨
  (¬ fltKey y ≤ fltKey gB ∧ fltKey L ≤ fltKey (fltDiv .double gC y)) ∨
  (fltKey y < fltKey gA ∧ ¬ fltKey L < fltKey (fltDiv .double gC y))

theorem finArg_finite {f : Fmt} {a : UInt64} (h : FinArg f a) : Finite a := ⟨h.1, h.2.1⟩

theorem fmag_lt_of_finite {a : UInt64} (h : Finite a) : fmag a < infMag := by
  have h1 := h.1; have h2 := h.2
  unfold fnan? at h1; unfold finf? at h2
  simp at h1 h2; omega

theorem key_lt_inf {a : UInt64} (h : Finite a) : fltKey a < infMag ∧ -(infMag : Int) < fltKey a := by
  have := natAbs_fltKey a; have := fmag_lt_of_finite h; omega

theorem maxKey : fltKey (fltMaxBits .double) = (infMag : Int) - 1 := by decide +kernel

/-- A finite value lies within the largest one. -/
theorem keyVal_le_max {a : UInt64} (h : Finite a) :
    keyVal (fltKey a) ≤ maxU ∧ -(maxU : Int) ≤ keyVal (fltKey a) := by
  have hk := key_lt_inf h
  have e := keyVal_max
  rw [maxKey] at e
  constructor
  · rw [← e]; exact keyVal_mono (by omega)
  · have := keyVal_mono (show -((infMag : Int) - 1) ≤ fltKey a by omega)
    rw [keyVal_neg, e] at this; exact this

theorem maxU_ge : (2 : Rat) ^ 1000 * (unitScale : Rat) ≤ (maxU : Rat) := by
  rw [two_pow_cast]; unfold unitScale; rw [← Rat.natCast_mul]
  exact Rat.natCast_le_natCast.2 (by decide +kernel)

theorem maxU_le : (maxU : Rat) ≤ (2 : Rat) ^ 1024 * (unitScale : Rat) := by
  rw [two_pow_cast]; unfold unitScale; rw [← Rat.natCast_mul]
  exact Rat.natCast_le_natCast.2 (by decide +kernel)

theorem unitScale_eq : (unitScale : Rat) = (2 : Rat) ^ 1074 := by unfold unitScale; rw [two_pow_cast]

/-- The rounding error of `rval` (binary64): one unit and a relative `2^-52`. -/
theorem rval_err (r : Rat) :
    (rval .double r : Rat) ≤ r + (1 + (if 0 ≤ r then r else -r) / (2 : Rat) ^ 52) ∧
      r - (1 + (if 0 ≤ r then r else -r) / (2 : Rat) ^ 52) ≤ (rval .double r : Rat) := by
  unfold rval
  have e53 : (2 : Rat) ^ 53 = 2 * (2 : Rat) ^ 52 := by rw [Rat.pow_succ]; grind
  have hp := pow2_pos 52
  by_cases h : 0 ≤ r
  · rw [if_pos h, if_pos h]
    have := rnd_err .double h
    simp only [Fmt.qmin, Fmt.prec, Rat.pow_zero] at this
    rw [e53] at this
    have hd : 2 * r / (2 * (2 : Rat) ^ 52) = r / (2 : Rat) ^ 52 := by
      have : (2 : Rat) ^ 52 ≠ 0 := Rat.ne_of_gt hp
      grind
    rw [hd] at this
    push_cast; constructor <;> grind
  · rw [if_neg h, if_neg h]
    have := rnd_err .double (show 0 ≤ -r by grind)
    simp only [Fmt.qmin, Fmt.prec, Rat.pow_zero] at this
    rw [e53] at this
    have hd : 2 * -r / (2 * (2 : Rat) ^ 52) = -r / (2 : Rat) ^ 52 := by
      have : (2 : Rat) ^ 52 ≠ 0 := Rat.ne_of_gt hp
      grind
    rw [hd] at this
    push_cast; constructor <;> grind

/-- A magnitude up to `2^2096` rounds to a finite binary64 value. -/
theorem rnd_lt_ovf {x : Rat} (hx : 0 ≤ x) (hb : x ≤ (2 : Rat) ^ 2096) : rnd .double x < Fmt.ovf .double := by
  have := rnd_err .double hx
  simp only [Fmt.qmin, Fmt.prec, Rat.pow_zero] at this
  have hp := pow2_pos 53
  have h1 : 2 * x / (2 : Rat) ^ 53 ≤ 2 * x := by
    rw [rdiv_le_iff hp]
    have : (1 : Rat) ≤ (2 : Rat) ^ 53 := by rw [two_pow_cast]; exact_mod_cast (Nat.one_le_two_pow)
    have := Rat.mul_le_mul_of_nonneg_left this (show 0 ≤ 2 * x by grind)
    grind
  have h2 : (rnd .double x : Rat) < (2 : Rat) ^ 2098 := by
    have e : (2 : Rat) ^ 2098 = 4 * (2 : Rat) ^ 2096 := by
      rw [show 2098 = 2096 + 1 + 1 by rfl, Rat.pow_succ, Rat.pow_succ]; grind
    have : (1 : Rat) ≤ (2 : Rat) ^ 2096 := by rw [two_pow_cast]; exact_mod_cast (Nat.one_le_two_pow)
    grind
  rw [two_pow_cast] at h2
  have := Rat.natCast_lt_natCast.1 h2
  unfold Fmt.ovf; exact this

/-- A value of magnitude at most `2^2096` (units): `rkey` is finite and encodes `rval`. -/
theorem rkey_small {r : Rat} (hb : -(2 : Rat) ^ 2096 ≤ r ∧ r ≤ (2 : Rat) ^ 2096) :
    keyVal (rkey .double r) = rval .double r ∧ rkey .double r < infMag ∧ -(infMag : Int) < rkey .double r := by
  have hov : (if 0 ≤ r then rnd .double r else rnd .double (-r)) < Fmt.ovf .double := by
    split
    · exact rnd_lt_ovf (by grind) (by grind)
    · exact rnd_lt_ovf (by grind) (by grind)
  refine ⟨keyVal_rkey .double hov, ?_⟩
  unfold rkey
  have hlt : ∀ u, u < Fmt.ovf .double → posKey .double u < infMag := by
    intro u hu; unfold posKey; rw [if_neg (by omega)]
    have := encMag_lt (u := u) (by unfold Fmt.ovf at hu; omega); omega
  have h0 := posKey_nonneg .double
  split
  · rename_i h; rw [if_pos h] at hov; have := hlt _ hov; have := h0 (rnd .double r); omega
  · rename_i h; rw [if_neg h] at hov; have := hlt _ hov; have := h0 (rnd .double (-r)); omega

/-- `rkey z ≤ k` for a finite `k` of non-negative value bounds `z` by `k`'s value. -/
theorem le_of_rkey_le {z : Rat} {k : Int} (hk : k < infMag) (hk0 : 0 ≤ keyVal k) (h : rkey .double z ≤ k) :
    z ≤ (keyVal k : Rat) * (1 + 1 / (2 : Rat) ^ 50) + 2 := by
  apply Rat.not_lt.1
  intro hz
  have hz0 : 0 ≤ z := by
    have : (0 : Rat) ≤ (keyVal k : Rat) := by exact_mod_cast hk0
    have : (0 : Rat) ≤ (keyVal k : Rat) * (1 / (2 : Rat) ^ 50) :=
      Rat.mul_nonneg this (Rat.le_of_lt (one_div_pos (pow2_pos 50)))
    grind
  have herr := (rval_err z).2
  rw [if_pos hz0] at herr
  -- the rounded value exceeds k's value
  have hgt : (keyVal k : Rat) < (rval .double z : Rat) := by
    have hp := pow2_pos 52
    have e : (2 : Rat) ^ 52 = 4 * (2 : Rat) ^ 50 := by
      rw [show 52 = 50 + 1 + 1 by rfl, Rat.pow_succ, Rat.pow_succ]; grind
    have hk' : (0 : Rat) ≤ (keyVal k : Rat) := by exact_mod_cast hk0
    -- z / 2^52 ≤ z / 4 / 2^50 and z > K(1 + 2^-50) + 2
    have h1 : z / (2 : Rat) ^ 52 ≤ z * (1 / (2 : Rat) ^ 50) := by
      rw [e]
      have : (2 : Rat) ^ 50 ≠ 0 := Rat.ne_of_gt (pow2_pos 50)
      have hp50 := pow2_pos 50
      rw [rdiv_le_iff (by grind)]
      have : z * (1 / (2 : Rat) ^ 50) * (4 * (2 : Rat) ^ 50) = 4 * z := by grind
      rw [this]; grind
    have h2 : (keyVal k : Rat) * (1 / (2 : Rat) ^ 50) ≤ z * (1 / (2 : Rat) ^ 50) :=
      Rat.mul_le_mul_of_nonneg_right (by grind) (Rat.le_of_lt (one_div_pos (pow2_pos 50)))
    grind
  unfold rkey at h
  rw [if_pos hz0] at h
  unfold rval at hgt; rw [if_pos hz0] at hgt
  by_cases hov : rnd .double z < Fmt.ovf .double
  · have := keyVal_posKey .double hz0 hov
    have hlt : keyVal k < keyVal (posKey .double (rnd .double z)) := by
      rw [this]; exact_mod_cast hgt
    have := keyVal_mono h
    omega
  · unfold posKey at h; rw [if_pos (by omega)] at h; omega

theorem rnd_small {z : Rat} (h0 : 0 ≤ z) (h : z < 1 / 2) : rnd .double z = 0 := by
  have hf : z.floor = 0 := by
    have h1 := floor_nonneg h0
    have h2 := Rat.floor_le z
    have h3 : (z.floor : Rat) < 1 := by grind
    have : z.floor < 1 := by exact_mod_cast h3
    omega
  have hq : qexp .double z = 0 := by unfold qexp; rw [hf]; rfl
  simp only [rnd, hq]
  have e : z / (2 : Rat) ^ 0 = z := by rw [Rat.pow_zero]; grind
  rw [e, rne_eq]
  have : rneI z = 0 := by
    unfold rneI; simp only [hf]; rw [if_pos (by push_cast; grind)]
  rw [this]; rfl

theorem rnd_maxU : rnd .double (maxU : Rat) = maxU := by
  have hl : Nat.log2 maxU = 2097 := by decide +kernel
  have hMd : maxU = (2 ^ 53 - 1) * 2 ^ 2045 := by unfold maxU; rfl
  generalize maxU = M at hl hMd ⊢
  have hfl : (M : Rat).floor.toNat = M := by
    rw [show (M : Rat) = ((M : Int) : Rat) from (Rat.intCast_natCast M).symm, Rat.floor_intCast]; rfl
  simp only [rnd, qexp, hfl, hl, Fmt.qmin, Fmt.prec, show max 0 (2097 + 1 - 53) = 2045 by rfl]
  have e : (M : Rat) / (2 : Rat) ^ 2045 = ((2 ^ 53 - 1 : Nat) : Rat) := by
    rw [two_pow_cast, hMd, Rat.natCast_mul]
    exact Rat.mul_div_cancel (Rat.ne_of_gt (by rw [← two_pow_cast]; exact pow2_pos 2045))
  rw [e, rne_nat, hMd]

theorem posKey_maxU : posKey .double maxU = fltKey (fltMaxBits .double) := by decide +kernel

theorem fltPowR_zero' {f : Fmt} {a b : UInt64} (hb : fltKey b = 0) : fltPowR f a b = fltOneBits := by
  have : b &&& 0x7FFFFFFFFFFFFFFF = 0 := by
    have h2 : ((b &&& 0x7FFFFFFFFFFFFFFF).toNat : Int) = 0 := by
      unfold fltKey at hb; simp only at hb; split at hb <;> omega
    apply UInt64.toNat_inj.mp; simp only [UInt64.toNat_zero]; omega
  simp [fltPowR, this]

theorem fltPowR_kernel {f : Fmt} {a b : UInt64} (hb : fltKey b ≠ 0) : fltPowR f a b = powKernel f a b := by
  have : (b &&& 0x7FFFFFFFFFFFFFFF == 0) = false := by
    have h1 := natAbs_fltKey b
    have h2 : fmag b ≠ 0 := by intro h; rw [h] at h1; omega
    unfold fmag at h2
    simp only [beq_eq_false_iff_ne, ne_eq]
    intro h; apply h2; rw [h]; rfl
  simp [fltPowR, this]

/-- The ln step: `ln x` is near a rational `v` (`|v| < 747`), `L = lnKernel x` is finite and
its value is `v` rounded. -/
theorem ln_step {x : UInt64} (hx : FinArg .double x) (hpos : 0 < fltKey x) {ε : Rat} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ v : Rat, LnAbove (toQ x) (v - ε) ∧ LnBelow (toQ x) (v + ε) ∧ -747 < v ∧ v < 711 ∧
      Finite (lnKernel .double x) ∧
      (keyVal (fltKey (lnKernel .double x)) : Rat) = (rval .double (v * (unitScale : Rat)) : Rat) := by
  have hS := unitScale_pos
  have hxv := keyVal_pos hpos
  have hX0 : 0 < toQ x := by
    unfold toQ; rw [Rat.lt_div_iff hS]; simp; exact_mod_cast hxv
  obtain ⟨v, w, h1, h2, hn, hk⟩ := ln_correctly_rounded .double x hx hX0 ε hε
  have hw : w = v := by unfold Near at hn; split at hn <;> grind
  subst hw
  have hX1 : 1 / (unitScale : Rat) ≤ toQ x := by
    unfold toQ
    have : (1 : Rat) ≤ (keyVal (fltKey x) : Rat) := by exact_mod_cast hxv
    exact div_le_div_r this hS
  have hX2 : toQ x ≤ (maxU : Rat) / (unitScale : Rat) := by
    unfold toQ
    have := (keyVal_le_max (finArg_finite hx)).1
    exact div_le_div_r (by exact_mod_cast this) hS
  have c1 := ln_compat h1 (lnBelow_710 hX2)
  have c2 := ln_compat (lnAbove_m746 hX1) h2
  have hb : -(2 : Rat) ^ 2096 ≤ w * (unitScale : Rat) ∧ w * (unitScale : Rat) ≤ (2 : Rat) ^ 2096 := by
    rw [unitScale_eq]
    have e : (2 : Rat) ^ 2096 = (2 : Rat) ^ 1022 * (2 : Rat) ^ 1074 := two_pow_add 1022 1074 |>.symm
    have hp := pow2_pos 1074
    have h10 : (1024 : Rat) ≤ (2 : Rat) ^ 1022 := by
      have := two_pow_le (show 10 ≤ 1022 by decide); rw [two_pow_cast 10] at this; push_cast at this; grind
    rw [e]
    have m1 := Rat.mul_le_mul_of_nonneg_right (show w ≤ (2 : Rat) ^ 1022 by grind) (Rat.le_of_lt hp)
    have m2 := Rat.mul_le_mul_of_nonneg_right (show -(2 : Rat) ^ 1022 ≤ w by grind) (Rat.le_of_lt hp)
    constructor <;> grind
  obtain ⟨hv, hlt, hgt⟩ := rkey_small hb
  refine ⟨w, h1, h2, by grind, by grind, ?_, ?_⟩
  · rw [← hk] at hgt hlt; exact finite_of_key hgt hlt
  · rw [hk, hv]

/-! ### The algebra of the three cases -/

theorem rle_of_mul_le {a b c : Rat} (h : a * c ≤ b * c) (hc : 0 < c) : a ≤ b :=
  Rat.not_lt.1 (fun h' => Rat.not_lt.2 h (by have := Rat.mul_lt_mul_of_pos_left h' hc; grind))

theorem cast_le_maxU {z : Int} (h : z ≤ (maxU : Int)) : (z : Rat) ≤ (maxU : Rat) := by
  have := Rat.intCast_le_intCast.2 h; rwa [Rat.intCast_natCast] at this

theorem cast_ge_negMaxU {z : Int} (h : -(maxU : Int) ≤ z) : -(maxU : Rat) ≤ (z : Rat) := by
  have := Rat.intCast_le_intCast.2 h; rwa [Rat.intCast_neg, Rat.intCast_natCast] at this

theorem cast_ge_unitScale {z : Int} (h : (unitScale : Int) ≤ z) : (unitScale : Rat) ≤ (z : Rat) := by
  have := Rat.intCast_le_intCast.2 h; rwa [Rat.intCast_natCast] at this

theorem cast_le_negUnitScale {z : Int} (h : z ≤ -(unitScale : Int)) : (z : Rat) ≤ -(unitScale : Rat) := by
  have := Rat.intCast_le_intCast.2 h; rwa [Rat.intCast_neg, Rat.intCast_natCast] at this

theorem p52 : (2 : Rat) ^ 52 = 4503599627370496 := by
  rw [two_pow_cast]; exact congrArg (fun n : Nat => (n : Rat)) (by decide)

/-- `|a|`, by cases. -/
def rabs (a : Rat) : Rat := if 0 ≤ a then a else -a

theorem rabs_cases (a : Rat) : (0 ≤ a ∧ rabs a = a) ∨ (a < 0 ∧ rabs a = -a) := by
  unfold rabs; split <;> grind

theorem alg_D1 {Y v Lq K E T : Rat} (hYL : Y * Lq ≤ K) (h1 : v - Lq ≤ E + rabs v / 4503599627370496)
    (h2 : Lq - v ≤ E + rabs v / 4503599627370496) (hT : rabs Y * E ≤ T) :
    Y * v ≤ 0 ∨ Y * v * (1 - 1 / 4503599627370496) ≤ K + T := by
  rcases rabs_cases v with ⟨hv, ev⟩ | ⟨hv, ev⟩ <;> rcases rabs_cases Y with ⟨hY, eY⟩ | ⟨hY, eY⟩
  · rw [ev] at h1; rw [eY] at hT
    have := Rat.mul_le_mul_of_nonneg_left h1 hY
    right; grind
  · left; have := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt (show 0 < -Y by grind)) hv; grind
  · left; have := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt (show 0 < -v by grind)) hY; grind
  · rw [ev] at h2; rw [eY] at hT
    have := Rat.mul_le_mul_of_nonneg_left h2 (show 0 ≤ -Y by grind)
    right; grind

theorem alg_D2 {Y v Lq c E E' : Rat} (hY : 0 < Y) (hL : Lq ≤ c / Y + E') (h1 : v - Lq ≤ E + rabs v / 4503599627370496) :
    Y * v ≤ 0 ∨ Y * v * (1 - 1 / 4503599627370496) ≤ c + Y * (E + E') := by
  rcases rabs_cases v with ⟨hv, ev⟩ | ⟨hv, ev⟩
  · rw [ev] at h1
    have hh : v * (1 - 1 / 4503599627370496) ≤ c / Y + (E + E') := by grind
    have := Rat.mul_le_mul_of_nonneg_left hh (Rat.le_of_lt hY)
    have e : Y * (c / Y) = c := by have : Y ≠ 0 := Rat.ne_of_gt hY; grind
    right; grind
  · left; have := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt (show 0 < -v by grind)) (Rat.le_of_lt hY); grind

theorem alg_D3 {Y v Lq c E E' : Rat} (hY : Y < 0) (hL : c / Y - E' ≤ Lq) (h2 : Lq - v ≤ E + rabs v / 4503599627370496) :
    Y * v ≤ 0 ∨ Y * v * (1 - 1 / 4503599627370496) ≤ c + (-Y) * (E + E') := by
  rcases rabs_cases v with ⟨hv, ev⟩ | ⟨hv, ev⟩
  · left; have := Rat.mul_le_mul_of_nonneg_left hv (show 0 ≤ -Y by grind); grind
  · rw [ev] at h2
    have hh : c / Y - (E + E') ≤ v * (1 - 1 / 4503599627370496) := by grind
    have := Rat.mul_le_mul_of_nonneg_left hh (show 0 ≤ -Y by grind)
    have e : Y * (c / Y) = c := by have : Y ≠ 0 := Rat.ne_of_lt hY; grind
    right; grind

/-! ### The clause bounds `y · v` -/

theorem gC_facts : fltKey gC < infMag ∧ 0 ≤ keyVal (fltKey gC) ∧ Finite gC ∧
    keyVal (fltKey gC) * 100000000000 ≤ 70978271289338 * (unitScale : Int) ∧ 0 < keyVal (fltKey gC) := by
  refine ⟨by decide +kernel, by decide +kernel, ⟨by decide, by decide⟩, by decide +kernel, by decide +kernel⟩

theorem gB_facts : 0 < fltKey gB ∧ (unitScale : Int) ≤ keyVal (fltKey gB) := by decide +kernel
theorem gA_facts : keyVal (fltKey gA) ≤ -(unitScale : Int) ∧ fltKey gA < 0 := by decide +kernel

/-- **The clause bounds `y · v`**, `v` the rational `ln x` is near. -/
theorem yv_bound {y L : UInt64} (hy : Finite y) (hLf : Finite L) {v : Rat}
    (hv1 : -747 < v) (hv2 : v < 711)
    (hLv : (keyVal (fltKey L) : Rat) = (rval .double (v * (unitScale : Rat)) : Rat)) (hg : PowGuard y L) :
    toQ y * v ≤ cStar - 1 / 1000000000000000000 := by
  have hS := unitScale_pos
  have hSne : (unitScale : Rat) ≠ 0 := Rat.ne_of_gt hS
  have hSe := unitScale_eq
  -- the value of L against v
  have hE := rval_err (v * (unitScale : Rat))
  rw [← hLv, p52] at hE
  generalize hLu : keyVal (fltKey L) = Lu at hE hLv
  generalize hYu : keyVal (fltKey y) = Yu
  have hYq : toQ y = (Yu : Rat) / (unitScale : Rat) := by unfold toQ; rw [hYu]
  rw [hYq]
  generalize hY : (Yu : Rat) / (unitScale : Rat) = Y
  have hYuY : (Yu : Rat) = Y * (unitScale : Rat) := by rw [← hY]; grind
  generalize hLq : (Lu : Rat) / (unitScale : Rat) = Lq
  have hLuL : (Lu : Rat) = Lq * (unitScale : Rat) := by rw [← hLq]; grind
  have habs : rabs (v * (unitScale : Rat)) = rabs v * (unitScale : Rat) := by
    unfold rabs
    by_cases h : 0 ≤ v
    · rw [if_pos h, if_pos (Rat.mul_nonneg h (Rat.le_of_lt hS))]
    · rw [if_neg h, if_neg (by intro h'; have := Rat.mul_le_mul_of_nonneg_right (show v ≤ 0 by grind) (Rat.le_of_lt hS); grind)]
      grind
  have hE' : (if 0 ≤ v * (unitScale : Rat) then v * (unitScale : Rat) else -(v * (unitScale : Rat))) = rabs v * (unitScale : Rat) := by
    rw [← habs]; rfl
  rw [hE'] at hE
  -- Lq within 1/S + |v|/2^52 of v
  have hl1 : v - Lq ≤ 1 / (unitScale : Rat) + rabs v / 4503599627370496 := by
    have h := hE.2
    rw [hLuL] at h
    have : (v - Lq) * (unitScale : Rat) ≤ (1 / (unitScale : Rat) + rabs v / 4503599627370496) * (unitScale : Rat) := by
      have e : (1 / (unitScale : Rat)) * (unitScale : Rat) = 1 := by grind
      grind
    exact rle_of_mul_le this hS
  have hl2 : Lq - v ≤ 1 / (unitScale : Rat) + rabs v / 4503599627370496 := by
    have h := hE.1
    rw [hLuL] at h
    have : (Lq - v) * (unitScale : Rat) ≤ (1 / (unitScale : Rat) + rabs v / 4503599627370496) * (unitScale : Rat) := by
      have e : (1 / (unitScale : Rat)) * (unitScale : Rat) = 1 := by grind
      grind
    exact rle_of_mul_le this hS
  -- |Y| ≤ 2^1024, so |Y| / S ≤ 2^-50
  have hYb := keyVal_le_max hy
  rw [hYu] at hYb
  have hmax := maxU_le
  have hYabs : rabs Y * (1 / (unitScale : Rat)) ≤ 1 / 1000000000000000 := by
    have h1 : rabs Y * (unitScale : Rat) ≤ (maxU : Rat) := by
      have a1 : ((Yu : Int) : Rat) ≤ (maxU : Rat) := cast_le_maxU hYb.1
      have a2 : -(maxU : Rat) ≤ ((Yu : Int) : Rat) := cast_ge_negMaxU hYb.2
      rcases rabs_cases Y with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> grind
    have h2 : rabs Y ≤ (2 : Rat) ^ 1024 := by
      have := Rat.le_trans h1 hmax
      exact rle_of_mul_le this hS
    rw [hSe]
    have e : (2 : Rat) ^ 1024 * (1 / (2 : Rat) ^ 1074) = 1 / (2 : Rat) ^ 50 := by
      have := two_pow_add 1024 50
      have hp := pow2_pos 1074
      have hp50 := pow2_pos 50
      rw [show 1024 + 50 = 1074 by rfl] at this
      rw [← this]
      have : (2 : Rat) ^ 1024 ≠ 0 := Rat.ne_of_gt (pow2_pos 1024)
      have : (2 : Rat) ^ 50 ≠ 0 := Rat.ne_of_gt hp50
      grind
    have m := Rat.mul_le_mul_of_nonneg_right h2 (Rat.le_of_lt (one_div_pos (pow2_pos 1074)))
    rw [e] at m
    have : 1 / (2 : Rat) ^ 50 ≤ 1 / 1000000000000000 := by
      rw [two_pow_cast]
      apply inv_le_inv_of (by decide)
      exact_mod_cast (show (1000000000000000 : Nat) ≤ 2 ^ 50 by decide +kernel)
    grind
  have hS1 : 1 / (unitScale : Rat) ≤ 1 / 1000000000000000 := by
    apply inv_le_inv_of (by decide); rw [hSe, two_pow_cast]
    exact_mod_cast (show (1000000000000000 : Nat) ≤ 2 ^ 1074 by decide +kernel)
  obtain ⟨gC1, gC2, gC3, gC4, gC5⟩ := gC_facts
  generalize hCu : keyVal (fltKey gC) = Cu at gC2 gC4 gC5
  have hc0 : (Cu : Rat) ≤ 70978271289338 / 100000000000 * (unitScale : Rat) := by
    have : ((Cu * 100000000000 : Int) : Rat) ≤ ((70978271289338 * (unitScale : Int) : Int) : Rat) :=
      Rat.intCast_le_intCast.2 gC4
    push_cast at this; grind
  have hc00 : (0 : Rat) ≤ (Cu : Rat) := by exact_mod_cast gC2
  -- the target
  suffices hY : Y * v ≤ 0 ∨ Y * v * (1 - 1 / 4503599627370496) ≤ 70978271289338 / 100000000000 * (1 + 1 / 1000000000000000) + 4 / 1000000000000000 by
    unfold cStar; rcases hY with h | h <;> grind
  rcases hg with ⟨g1, g2, g3⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩
  · -- |y| ≤ 1e305 and fl(y · L) ≤ C
    have hm := (fltKey_fltMul .double hy hLf).1
    rw [hm, hYu, hLu] at g3
    have hb := le_of_rkey_le gC1 (by rw [hCu]; exact gC2) g3
    rw [hCu] at hb
    push_cast at hb
    rw [hYuY, hLuL] at hb
    have e : Y * (unitScale : Rat) * (Lq * (unitScale : Rat)) / (unitScale : Rat) = Y * Lq * (unitScale : Rat) := by grind
    rw [e] at hb
    have hYL : Y * Lq ≤ 70978271289338 / 100000000000 * (1 + 1 / 1000000000000000) + 2 / (unitScale : Rat) := by
      have h50 : (1 : Rat) / (2 : Rat) ^ 50 ≤ 1 / 1000000000000000 := by
        rw [two_pow_cast]; apply inv_le_inv_of (by decide)
        exact_mod_cast (show (1000000000000000 : Nat) ≤ 2 ^ 50 by decide +kernel)
      have hcb : (Cu : Rat) * (1 + 1 / (2 : Rat) ^ 50) ≤
          70978271289338 / 100000000000 * (unitScale : Rat) * (1 + 1 / 1000000000000000) :=
        mul_le_mul_nn hc0 (by grind) hc00 (by have := one_div_pos (pow2_pos 50); grind)
      have : Y * Lq * (unitScale : Rat) ≤ (70978271289338 / 100000000000 * (1 + 1 / 1000000000000000) + 2 / (unitScale : Rat)) * (unitScale : Rat) := by
        have e2 : 2 / (unitScale : Rat) * (unitScale : Rat) = 2 := by grind
        grind
      exact rle_of_mul_le this hS
    have hT : rabs Y * (1 / (unitScale : Rat)) ≤ 1 / 1000000000000000 := hYabs
    have := alg_D1 hYL hl1 hl2 hT
    rcases this with h | h
    · left; exact h
    · right; have : 2 / (unitScale : Rat) ≤ 2 / 1000000000000000 := by grind
      grind
  · -- y > 1e305 and L ≤ fl(C / y)
    have hyB : fltKey gB < fltKey y := by omega
    have hYB := keyVal_mono (Int.le_of_lt hyB)
    obtain ⟨gB1, gB2⟩ := gB_facts
    have hyk : fltKey y ≠ 0 := by omega
    rw [hYu] at hYB
    have hYge : (unitScale : Rat) ≤ (Yu : Rat) := cast_ge_unitScale (Int.le_trans gB2 hYB)
    have hYpos : 0 < Y := by rw [← hY]; rw [Rat.lt_div_iff hS]; grind
    have hY1 : 1 ≤ Y := by rw [← hY, rle_div_iff hS]; grind
    have hfm : fmag y ≠ 0 := by
      have := natAbs_fltKey y; intro h; rw [h] at this; omega
    have hq := (fltKey_fltDiv .double gC3 hy hfm).1
    rw [hCu, hYu] at hq
    -- the quotient's value
    have hzq : ((Cu * unitScale : Int) : Rat) / (Yu : Rat) = (Cu : Rat) / Y := by
      push_cast; rw [hYuY]; have : Y ≠ 0 := Rat.ne_of_gt hYpos; grind
    rw [hzq] at hq
    have hz0 : 0 ≤ (Cu : Rat) / Y := div_nonneg' hc00 hYpos
    have hzb : (Cu : Rat) / Y ≤ (Cu : Rat) := by
      rw [rdiv_le_iff hYpos]; have := Rat.mul_le_mul_of_nonneg_left hY1 hc00; grind
    have hsmall : -(2 : Rat) ^ 2096 ≤ (Cu : Rat) / Y ∧ (Cu : Rat) / Y ≤ (2 : Rat) ^ 2096 := by
      have : (Cu : Rat) ≤ (2 : Rat) ^ 2096 := by
        have e : (2 : Rat) ^ 2096 = (2 : Rat) ^ 1022 * (2 : Rat) ^ 1074 := (two_pow_add 1022 1074).symm
        rw [e, ← hSe]
        have : (70978271289338 / 100000000000 : Rat) ≤ (2 : Rat) ^ 1022 := by
          have := two_pow_le (show 10 ≤ 1022 by decide); rw [two_pow_cast 10] at this; push_cast at this; grind
        have := Rat.mul_le_mul_of_nonneg_right this (Rat.le_of_lt hS)
        grind
      have : (0 : Rat) ≤ (2 : Rat) ^ 2096 := Rat.le_of_lt (pow2_pos 2096)
      constructor <;> grind
    obtain ⟨hqv, _, _⟩ := rkey_small hsmall
    have hle := keyVal_mono g2
    rw [hq, hqv, hLu] at hle
    have hqe := (rval_err ((Cu : Rat) / Y)).1
    rw [if_pos hz0, p52] at hqe
    have hLq2 : Lq ≤ (Cu : Rat) / (unitScale : Rat) * (1 + 1 / 4503599627370496) / Y + 1 / (unitScale : Rat) := by
      have h : (Lu : Rat) ≤ (Cu : Rat) / Y + (1 + (Cu : Rat) / Y / 4503599627370496) := by
        have : ((Lu : Int) : Rat) ≤ ((rval .double ((Cu : Rat) / Y) : Int) : Rat) := by exact_mod_cast hle
        grind
      rw [hLuL] at h
      have : Lq * (unitScale : Rat) ≤ ((Cu : Rat) / (unitScale : Rat) * (1 + 1 / 4503599627370496) / Y + 1 / (unitScale : Rat)) * (unitScale : Rat) := by
        have hYne : Y ≠ 0 := Rat.ne_of_gt hYpos
        have e : ((Cu : Rat) / (unitScale : Rat) * (1 + 1 / 4503599627370496) / Y + 1 / (unitScale : Rat)) * (unitScale : Rat)
            = (Cu : Rat) / Y + (1 + (Cu : Rat) / Y / 4503599627370496) := by grind
        rw [e]; exact h
      exact rle_of_mul_le this hS
    have := alg_D2 hYpos hLq2 hl1
    rcases this with h | h
    · left; exact h
    · right
      have hc1 : (Cu : Rat) / (unitScale : Rat) ≤ 70978271289338 / 100000000000 := by
        rw [rdiv_le_iff hS]; exact hc0
      have hc2 : (Cu : Rat) / (unitScale : Rat) * (1 + 1 / 4503599627370496) ≤
          70978271289338 / 100000000000 * (1 + 1 / 1000000000000000) := by
        have : (0 : Rat) ≤ (Cu : Rat) / (unitScale : Rat) := div_nonneg' hc00 hS
        have := mul_le_mul_nn hc1 (show (1 + 1 / 4503599627370496 : Rat) ≤ 1 + 1 / 1000000000000000 by grind) this (by grind)
        exact this
      have hYE : Y * (1 / (unitScale : Rat) + 1 / (unitScale : Rat)) ≤ 2 / 1000000000000000 := by
        have : rabs Y = Y := by unfold rabs; rw [if_pos (Rat.le_of_lt hYpos)]
        rw [this] at hYabs; grind
      grind
  · -- y < -1e305 and L ≥ fl(C / y)
    have hYA := keyVal_mono (Int.le_of_lt g1)
    obtain ⟨gA1, gA2⟩ := gA_facts
    have hyk : fltKey y ≠ 0 := by omega
    rw [hYu] at hYA
    have hYle : (Yu : Rat) ≤ -(unitScale : Rat) := cast_le_negUnitScale (Int.le_trans hYA gA1)
    have hYneg : Y < 0 := by rw [← hY, Rat.div_lt_iff hS]; grind
    have hYm1 : Y ≤ -1 := by rw [← hY, rdiv_le_iff hS]; grind
    have hfm : fmag y ≠ 0 := by
      have := natAbs_fltKey y; intro h; rw [h] at this; omega
    have hq := (fltKey_fltDiv .double gC3 hy hfm).1
    rw [hCu, hYu] at hq
    have hzq : ((Cu * unitScale : Int) : Rat) / (Yu : Rat) = (Cu : Rat) / Y := by
      push_cast; rw [hYuY]; have : Y ≠ 0 := Rat.ne_of_lt hYneg; grind
    rw [hzq] at hq
    have hz0 : (Cu : Rat) / Y ≤ 0 := by
      have : 0 ≤ (Cu : Rat) / (-Y) := div_nonneg' hc00 (by grind)
      have e : (Cu : Rat) / (-Y) = -((Cu : Rat) / Y) := by have : Y ≠ 0 := Rat.ne_of_lt hYneg; grind
      grind
    have hzb : -(Cu : Rat) ≤ (Cu : Rat) / Y := by
      have : (Cu : Rat) / (-Y) ≤ (Cu : Rat) := by
        rw [rdiv_le_iff (by grind)]; have := Rat.mul_le_mul_of_nonneg_left (show 1 ≤ -Y by grind) hc00; grind
      have e : (Cu : Rat) / (-Y) = -((Cu : Rat) / Y) := by have : Y ≠ 0 := Rat.ne_of_lt hYneg; grind
      grind
    have hsmall : -(2 : Rat) ^ 2096 ≤ (Cu : Rat) / Y ∧ (Cu : Rat) / Y ≤ (2 : Rat) ^ 2096 := by
      have : (Cu : Rat) ≤ (2 : Rat) ^ 2096 := by
        have e : (2 : Rat) ^ 2096 = (2 : Rat) ^ 1022 * (2 : Rat) ^ 1074 := (two_pow_add 1022 1074).symm
        rw [e, ← hSe]
        have : (70978271289338 / 100000000000 : Rat) ≤ (2 : Rat) ^ 1022 := by
          have := two_pow_le (show 10 ≤ 1022 by decide); rw [two_pow_cast 10] at this; push_cast at this; grind
        have := Rat.mul_le_mul_of_nonneg_right this (Rat.le_of_lt hS)
        grind
      have : (0 : Rat) ≤ (2 : Rat) ^ 2096 := Rat.le_of_lt (pow2_pos 2096)
      constructor <;> grind
    obtain ⟨hqv, _, _⟩ := rkey_small hsmall
    have hge := keyVal_mono (Int.not_lt.1 g2)
    rw [hq, hqv, hLu] at hge
    have hzn : (Cu : Rat) / Y < 0 := by
      have hc0p : (0 : Rat) < (Cu : Rat) := by exact_mod_cast gC5
      have : 0 < (Cu : Rat) / (-Y) := by rw [Rat.lt_div_iff (by grind)]; grind
      have e : (Cu : Rat) / (-Y) = -((Cu : Rat) / Y) := by have : Y ≠ 0 := Rat.ne_of_lt hYneg; grind
      grind
    have hqe := (rval_err ((Cu : Rat) / Y)).2
    rw [if_neg (by grind), p52] at hqe
    have hLq2 : (Cu : Rat) / (unitScale : Rat) * (1 + 1 / 4503599627370496) / Y - 1 / (unitScale : Rat) ≤ Lq := by
      have h : (Cu : Rat) / Y - (1 + -((Cu : Rat) / Y) / 4503599627370496) ≤ (Lu : Rat) := by
        have : ((rval .double ((Cu : Rat) / Y) : Int) : Rat) ≤ ((Lu : Int) : Rat) := by exact_mod_cast hge
        grind
      rw [hLuL] at h
      have : ((Cu : Rat) / (unitScale : Rat) * (1 + 1 / 4503599627370496) / Y - 1 / (unitScale : Rat)) * (unitScale : Rat) ≤ Lq * (unitScale : Rat) := by
        have hYne : Y ≠ 0 := Rat.ne_of_lt hYneg
        have e : ((Cu : Rat) / (unitScale : Rat) * (1 + 1 / 4503599627370496) / Y - 1 / (unitScale : Rat)) * (unitScale : Rat)
            = (Cu : Rat) / Y - (1 + -((Cu : Rat) / Y) / 4503599627370496) := by grind
        rw [e]; exact h
      exact rle_of_mul_le this hS
    have := alg_D3 hYneg hLq2 hl2
    rcases this with h | h
    · left; exact h
    · right
      have hc1 : (Cu : Rat) / (unitScale : Rat) ≤ 70978271289338 / 100000000000 := by
        rw [rdiv_le_iff hS]; exact hc0
      have hc2 : (Cu : Rat) / (unitScale : Rat) * (1 + 1 / 4503599627370496) ≤
          70978271289338 / 100000000000 * (1 + 1 / 1000000000000000) := by
        have : (0 : Rat) ≤ (Cu : Rat) / (unitScale : Rat) := div_nonneg' hc00 hS
        exact mul_le_mul_nn hc1 (show (1 + 1 / 4503599627370496 : Rat) ≤ 1 + 1 / 1000000000000000 by grind) this (by grind)
      have hYE : (-Y) * (1 / (unitScale : Rat) + 1 / (unitScale : Rat)) ≤ 2 / 1000000000000000 := by
        have : rabs Y = -Y := by unfold rabs; rw [if_neg (by grind)]
        rw [this] at hYabs; grind
      grind

/-! ### The theorem -/

theorem bnd_alg {M v w d : Rat} (hM : 100000000000000000000 ≤ M) (hv : v - 1 < M * (1 - 1 / 1000000000000000))
    (hv0 : 0 ≤ v) (hw : w ≤ v + d * v) (hd : d ≤ 1 / 10000000000000000000000000000000000000000) : w ≤ M := by
  have h1 : d * v ≤ 1 / 10000000000000000000000000000000000000000 * v := Rat.mul_le_mul_of_nonneg_right hd hv0
  grind

theorem quarter_lt : 1 / (2 : Rat) ^ 925 < 1 / 2 := by
  have h4 : (4 : Rat) ≤ (2 : Rat) ^ 925 := by
    have := two_pow_le (show 2 ≤ 925 by decide)
    rw [show (2 : Rat) ^ 2 = 4 by rw [Rat.pow_succ, Rat.pow_one]; grind] at this; exact this
  have := inv_le_inv_of (show (0 : Rat) < 4 by decide) h4
  grind

theorem powDelta_le : powDelta ≤ 1 / 10000000000000000000000000000000000000000 := by
  unfold powDelta
  apply inv_le_inv_of (by decide)
  rw [two_pow_cast]; exact Rat.natCast_le_natCast.2 (by decide +kernel)

theorem powDelta_pos : 0 < powDelta := by unfold powDelta; exact one_div_pos (pow2_pos 140)

theorem fltOne_keys : 0 ≤ fltKey fltOneBits ∧ fltKey fltOneBits ≤ fltKey (fltMaxBits .double) := by
  decide +kernel

theorem maxKey_pos : 0 ≤ fltKey (fltMaxBits .double) := by decide +kernel

theorem toQ_abs_le {a : UInt64} (h : Finite a) : rabs (toQ a) ≤ (2 : Rat) ^ 1024 := by
  have hS := unitScale_pos
  have hb := keyVal_le_max h
  have a1 := cast_le_maxU hb.1
  have a2 := cast_ge_negMaxU hb.2
  have hm := maxU_le
  unfold toQ
  rcases rabs_cases ((keyVal (fltKey a) : Rat) / (unitScale : Rat)) with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e]
  · rw [rdiv_le_iff hS]; grind
  · have : -((keyVal (fltKey a) : Rat) / (unitScale : Rat)) = (-(keyVal (fltKey a) : Rat)) / (unitScale : Rat) := by grind
    rw [this, rdiv_le_iff hS]; grind

/-- **The margin of `Math.power`** (R-17-MATH-11, R-17-MATH-15): for a finite binary64 base
`x > 0` and exponent `y` satisfying `power`'s clause (`PowGuard`, with `L` the `ln` kernel's
result), `x ** y` (`fltPowR`) is finite and not negative: its key lies between `0` and the largest
binary64 value's. From the axioms `ln_correctly_rounded` and `power_within_bound` only. -/
theorem pow_margin {x y : UInt64} (hx : FinArg .double x) (hy : FinArg .double y) (hpos : 0 < fltKey x)
    (hg : PowGuard y (lnKernel .double x)) :
    0 ≤ fltKey (fltPowR .double x y) ∧ fltKey (fltPowR .double x y) ≤ fltKey (fltMaxBits .double) := by
  by_cases hy0 : fltKey y = 0
  · rw [fltPowR_zero' hy0]; exact fltOne_keys
  rw [fltPowR_kernel hy0]
  have hS := unitScale_pos
  have hSe := unitScale_eq
  -- ln x near v
  have hε0 : (0 : Rat) < 1 / (2 : Rat) ^ 1100 := one_div_pos (pow2_pos 1100)
  have hε01 : 1 / (2 : Rat) ^ 1100 ≤ 1 := one_div_le_one (by
    have := two_pow_le (show 0 ≤ 1100 by decide); rw [Rat.pow_zero] at this; exact this)
  obtain ⟨v, hA, hB, hv1, hv2, hLf, hLv⟩ := ln_step hx hpos hε0 hε01
  have hyv := yv_bound (finArg_finite hy) hLf hv1 hv2 hLv hg
  generalize hYdef : toQ y = Y at hyv
  generalize hXdef : toQ x = X at hA hB
  have hX0 : 0 < X := by
    rw [← hXdef]; unfold toQ; rw [Rat.lt_div_iff hS]; simp; exact_mod_cast keyVal_pos hpos
  have hXne : X ≠ 0 := Rat.ne_of_gt hX0
  have hYabs : rabs Y ≤ (2 : Rat) ^ 1024 := by rw [← hYdef]; exact toQ_abs_le (finArg_finite hy)
  have hYε : rabs Y * (1 / (2 : Rat) ^ 1100) ≤ 1 / 1000000000000000000 := by
    have m := Rat.mul_le_mul_of_nonneg_right hYabs (Rat.le_of_lt hε0)
    have e : (2 : Rat) ^ 1024 * (1 / (2 : Rat) ^ 1100) = 1 / (2 : Rat) ^ 76 := by
      have := two_pow_add 1024 76
      rw [show 1024 + 76 = 1100 by rfl] at this
      rw [← this]
      have : (2 : Rat) ^ 1024 ≠ 0 := Rat.ne_of_gt (pow2_pos 1024)
      have : (2 : Rat) ^ 76 ≠ 0 := Rat.ne_of_gt (pow2_pos 76)
      grind
    rw [e] at m
    have : 1 / (2 : Rat) ^ 76 ≤ 1 / 1000000000000000000 := by
      apply inv_le_inv_of (by decide); rw [two_pow_cast]; exact Rat.natCast_le_natCast.2 (by decide +kernel)
    grind
  have hY0 : Y ≠ 0 := by
    rw [← hYdef]; unfold toQ
    intro h
    have hk : keyVal (fltKey y) ≠ 0 := by
      rcases Int.lt_or_gt_of_ne hy0 with h1 | h1
      · have := keyVal_neg_of_neg h1; omega
      · have := keyVal_pos h1; omega
    have : (keyVal (fltKey y) : Rat) = 0 := by
      have e := Rat.div_mul_cancel (a := (keyVal (fltKey y) : Rat)) (Rat.ne_of_gt hS)
      rw [h] at e; grind
    exact hk (by exact_mod_cast this)
  -- the certificates of `x^y < powBnd` and `x^y > 0`
  have hbelow : PowBelow X Y powBnd := by
    unfold PowBelow; rw [if_neg hXne]
    rcases (show Y < 0 ∨ 0 < Y by grind) with hYn | hYp
    · refine ⟨v - 1 / (2 : Rat) ^ 1100, Or.inr (Or.inl ⟨hYn, hA, expBelow_mono ?_ expBelow_cStar⟩)⟩
      have : rabs Y = -Y := by unfold rabs; rw [if_neg (by grind)]
      rw [this] at hYε; grind
    · refine ⟨v + 1 / (2 : Rat) ^ 1100, Or.inl ⟨hYp, hB, expBelow_mono ?_ expBelow_cStar⟩⟩
      have : rabs Y = Y := by unfold rabs; rw [if_pos (by grind)]
      rw [this] at hYε; grind
  have habove : PowAbove X Y 0 := by
    unfold PowAbove; rw [if_neg hXne]
    rcases (show Y < 0 ∨ 0 < Y by grind) with hYn | hYp
    · exact ⟨v + 1 / (2 : Rat) ^ 1100, Or.inr (Or.inl ⟨hYn, hB, expAbove_zero _⟩)⟩
    · exact ⟨v - 1 / (2 : Rat) ^ 1100, Or.inl ⟨hYp, hA, expAbove_zero _⟩⟩
  have hdom : 0 < toQ x ∨ (toQ x = 0 ∧ 0 < toQ y) := Or.inl (by rw [hXdef]; exact hX0)
  have hδ := powDelta_le
  have hδ0 := powDelta_pos
  constructor
  · -- not negative
    have hε1 : (0 : Rat) < 1 / (2 : Rat) ^ 2000 := one_div_pos (pow2_pos 2000)
    obtain ⟨v', w', _, h2, hn, hk⟩ := power_within_bound .double x y hx hy hdom _ hε1
    rw [hXdef, hYdef] at h2
    have hc := pow_compat habove h2
    rw [hk]
    unfold rkey
    by_cases hw : 0 ≤ w' * (unitScale : Rat)
    · rw [if_pos hw]; exact posKey_nonneg _ _
    · rw [if_neg hw]
      have hw' : w' < 0 := by
        apply Rat.not_le.1; intro h; exact hw (Rat.mul_nonneg h (Rat.le_of_lt hS))
      unfold Near at hn
      have hv' : v' < 0 := by
        apply Rat.not_le.1; intro h
        rw [if_pos h] at hn
        have : powDelta * v' ≤ v' := by
          have := Rat.mul_le_mul_of_nonneg_right (show powDelta ≤ 1 by grind) h; grind
        grind
      rw [if_neg (by grind)] at hn
      have hwlo : -(2 * (1 / (2 : Rat) ^ 2000)) ≤ w' := by
        have : powDelta * v' ≥ -(1 / (2 : Rat) ^ 2000) := by
          have m := Rat.mul_le_mul_of_nonneg_left (show -(1 / (2 : Rat) ^ 2000) ≤ v' by grind) (Rat.le_of_lt hδ0)
          have m2 := Rat.mul_le_mul_of_nonneg_right (show powDelta ≤ 1 by grind) (Rat.le_of_lt hε1)
          grind
        grind
      have hsmall : -(w' * (unitScale : Rat)) < 1 / 2 := by
        have m := Rat.mul_le_mul_of_nonneg_right (show -w' ≤ 2 * (1 / (2 : Rat) ^ 2000) by grind) (Rat.le_of_lt hS)
        have e : 2 * (1 / (2 : Rat) ^ 2000) * (unitScale : Rat) = 1 / (2 : Rat) ^ 925 := by
          rw [hSe]
          have := two_pow_add 925 1074
          rw [show 925 + 1074 = 1999 by rfl] at this
          have e2 : (2 : Rat) ^ 2000 = 2 * (2 : Rat) ^ 1999 := by
            rw [show 2000 = 1999 + 1 by rfl, Rat.pow_succ]; grind
          rw [e2, ← this]
          have : (2 : Rat) ^ 925 ≠ 0 := Rat.ne_of_gt (pow2_pos 925)
          have : (2 : Rat) ^ 1074 ≠ 0 := Rat.ne_of_gt (pow2_pos 1074)
          grind
        rw [e] at m
        have := quarter_lt
        grind
      rw [rnd_small (by grind) hsmall, posKey_zero]; omega
  · -- finite
    obtain ⟨v', w', h1, _, hn, hk⟩ := power_within_bound .double x y hx hy hdom 1 (by decide)
    rw [hXdef, hYdef] at h1
    have hc := pow_compat h1 hbelow
    have hM := maxU_ge
    have hM' : (100000000000000000000 : Rat) ≤ (maxU : Rat) / (unitScale : Rat) := by
      rw [rle_div_iff hS]
      have : (100000000000000000000 : Rat) ≤ (2 : Rat) ^ 1000 := by
        rw [two_pow_cast]; exact Rat.natCast_le_natCast.2 (by decide +kernel)
      have := Rat.mul_le_mul_of_nonneg_right this (Rat.le_of_lt hS)
      grind
    generalize hMq : (maxU : Rat) / (unitScale : Rat) = M at hM'
    have hB : powBnd = M * (1 - 1 / 1000000000000000) := by unfold powBnd; rw [hMq]
    rw [hB] at hc
    have hwM : w' ≤ M := by
      unfold Near at hn
      split at hn
      · exact bnd_alg hM' hc (by assumption) hn.2 hδ
      · have : powDelta * (-v') ≤ 1 * (-v') :=
          Rat.mul_le_mul_of_nonneg_right (show powDelta ≤ 1 by grind) (by grind)
        grind
    rw [hk]
    unfold rkey
    by_cases hw : 0 ≤ w' * (unitScale : Rat)
    · rw [if_pos hw]
      have hwu : w' * (unitScale : Rat) ≤ (maxU : Rat) := by
        have := Rat.mul_le_mul_of_nonneg_right hwM (Rat.le_of_lt hS)
        rw [← hMq] at this
        have e : (maxU : Rat) / (unitScale : Rat) * (unitScale : Rat) = (maxU : Rat) := Rat.div_mul_cancel (Rat.ne_of_gt hS)
        grind
      have := posKey_mono .double (rnd_mono .double hw hwu)
      rw [rnd_maxU, posKey_maxU] at this
      exact this
    · rw [if_neg hw]
      have := posKey_nonneg .double (rnd .double (-(w' * (unitScale : Rat))))
      have := maxKey_pos
      omega

end Core.MathAxioms
