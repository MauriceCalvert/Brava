/-
Featherweight Brava — the proof layer's float intervals are sound (finding #480).

`Proof.fltArith` computes the key interval of a float `+`, `-`, `*`, `/` from its
operands' key intervals. Here: for finite operands whose keys lie in those
intervals, the result of the core's IEEE operation (`Ieee`) is not NaN and its key
lies in the computed interval. The facts used are `IeeeSound`'s: exact values are
monotone in the key, the exact result over a box lies between the corners, and the
key of the rounded result is monotone in the exact result.
-/
import Featherweight.Sound
import Featherweight.IeeeSound

namespace Core.FloatSound

open Core Core.Proof Core.IeeeSound

/-- The float operation a primitive denotes. -/
def fop (op : Prim) (f : Fmt) (a b : UInt64) : UInt64 :=
  match op with
  | .add => fltAdd f a b
  | .sub => fltSub f a b
  | .mul => fltMul f a b
  | _ => fltDiv f a b

/-- A float known by its keys: not NaN, its key in `l..h`. -/
def InKeys (b : UInt64) (l h : Int) : Prop := fnan? b = false ∧ l ≤ fltKey b ∧ fltKey b ≤ h

theorem finite_of_inKeys {b : UInt64} {l h : Int} (hb : InKeys b l h) (hf : fltFin l h = true) :
    Finite b := by
  simp only [fltFin, Bool.and_eq_true, decide_eq_true_eq] at hf
  obtain ⟨_, h1, h2⟩ := hb
  exact finite_of_key (by omega) (by omega)

theorem intCast_le {a b : Int} (h : a ≤ b) : ((a : Int) : Rat) ≤ ((b : Int) : Rat) :=
  Rat.intCast_le_intCast.2 h

theorem unitScale_pos : (0 : Rat) < (unitScale : Rat) := by
  have : (0 : Nat) < unitScale := Nat.two_pow_pos _
  exact Rat.natCast_lt_natCast.2 this

theorem unitScale_posI : (0 : Int) < unitScale := by
  have : 0 < unitScale := Nat.two_pow_pos _; omega

theorem scaled_nonneg (A : Int) : (0 ≤ ((A * unitScale : Int) : Rat)) ↔ 0 ≤ A := by
  rw [show (0 : Rat) = ((0 : Int) : Rat) by rfl, Rat.intCast_le_intCast]
  constructor
  · intro h; refine Int.not_lt.1 fun hc => ?_
    have := Int.mul_lt_mul_of_pos_right hc unitScale_posI; omega
  · intro h; exact Int.mul_nonneg h (by have := unitScale_posI; omega)

theorem scaled_nonpos (A : Int) : (((A * unitScale : Int) : Rat) ≤ 0) ↔ A ≤ 0 := by
  rw [show (0 : Rat) = ((0 : Int) : Rat) by rfl, Rat.intCast_le_intCast]
  constructor
  · intro h; refine Int.not_lt.1 fun hc => ?_
    have := Int.mul_lt_mul_of_pos_right hc unitScale_posI; omega
  · intro h; have := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt unitScale_posI); omega

/-- **The float interval of `+`, `-`, `*`, `/` is sound**: on operands in the
intervals, the operation's result is not NaN and lies in the result interval. -/
theorem fltArith_sound {op : Prim} {f g : Fmt} {l1 h1 l2 h2 : Int} {r : AVal} {a b : UInt64}
    (hr : fltArith op (.flt f l1 h1) (.flt g l2 h2) = some r) (ha : InKeys a l1 h1) (hb : InKeys b l2 h2) :
    f = g ∧ (op = .quot → fmag b ≠ 0) ∧ ∃ lo hi, r = .flt f lo hi ∧ InKeys (fop op f a b) lo hi := by
  dsimp only [fltArith] at hr
  by_cases hc : f = g ∧ fltFin l1 h1 = true ∧ fltFin l2 h2 = true
  · rw [if_pos hc] at hr
    obtain ⟨rfl, hf1, hf2⟩ := hc
    have fa := finite_of_inKeys ha hf1
    have fb := finite_of_inKeys hb hf2
    have xa1 := keyVal_mono ha.2.1
    have xa2 := keyVal_mono ha.2.2
    have xb1 := keyVal_mono hb.2.1
    have xb2 := keyVal_mono hb.2.2
    have hb1 := hb.2.1
    have hb2 := hb.2.2
    refine ⟨rfl, ?_⟩
    split at hr
    · -- add
      cases hr
      refine ⟨by simp, _, _, rfl, ?_⟩
      obtain ⟨hk, hn⟩ := fltKey_fltAdd f fa fb
      refine ⟨hn, ?_, ?_⟩ <;> simp only [fop] <;> rw [hk] <;> apply rkey_mono <;> apply intCast_le <;> omega
    · -- sub
      cases hr
      refine ⟨by simp, _, _, rfl, ?_⟩
      obtain ⟨hk, hn⟩ := fltKey_fltSub f fa fb
      refine ⟨hn, ?_, ?_⟩ <;> simp only [fop] <;> rw [hk] <;> apply rkey_mono <;> apply intCast_le <;> omega
    · -- mul: the exact product lies between the corner products
      cases hr
      refine ⟨by simp, _, _, rfl, ?_⟩
      obtain ⟨hk, hn⟩ := fltKey_fltMul f fa fb
      have hm := Itv.mul_mem (Itv.mem_range xa1 xa2) (Itv.mem_range xb1 xb2)
      simp only [Itv.mul, Itv.range] at hm
      obtain ⟨hm1, hm2⟩ := hm
      have e1 := hm1 _ rfl
      have e2 := hm2 _ rfl
      refine ⟨hn, ?_, ?_⟩ <;> simp only [fop] <;> rw [hk] <;> apply rkey_mono <;>
        apply div_le_div_r _ unitScale_pos <;> apply intCast_le <;> assumption
    · -- quot: a divisor of one sign
      rename_i hl
      have hnz : fmag b ≠ 0 := by
        intro h0
        have := natAbs_fltKey b
        split at hr <;> (try split at hr) <;> (try cases hr) <;> omega
      refine ⟨fun _ => hnz, ?_⟩
      obtain ⟨hk, hn⟩ := fltKey_fltDiv f fa fb hnz
      have sA1 : ((keyVal l1 * unitScale : Int) : Rat) ≤ ((keyVal (fltKey a) * unitScale : Int) : Rat) :=
        intCast_le (Int.mul_le_mul_of_nonneg_right xa1 (by omega))
      have sA2 : ((keyVal (fltKey a) * unitScale : Int) : Rat) ≤ ((keyVal h1 * unitScale : Int) : Rat) :=
        intCast_le (Int.mul_le_mul_of_nonneg_right xa2 (by omega))
      have sB1 := intCast_le xb1
      have sB2 := intCast_le xb2
      split at hr
      · rename_i hpos
        cases hr
        have hC : (0 : Rat) < ((keyVal l2 : Int) : Rat) := by
          have := keyVal_pos hpos
          exact Rat.intCast_lt_intCast.2 this
        have box := div_box_pos sA1 sA2 sB1 sB2 hC
        simp only [scaled_nonneg] at box
        refine ⟨_, _, rfl, hn, ?_, ?_⟩ <;> simp only [fop] <;> rw [hk] <;> apply rkey_mono <;>
          unfold qdiv
        · exact box.1
        · exact box.2
      · split at hr
        · rename_i hneg
          cases hr
          have hD : ((keyVal h2 : Int) : Rat) < 0 := by
            have := keyVal_neg_of_neg hneg
            exact Rat.intCast_lt_intCast.2 this
          have box := div_box_neg sA1 sA2 sB1 sB2 hD
          simp only [scaled_nonpos] at box
          refine ⟨_, _, rfl, hn, ?_, ?_⟩ <;> simp only [fop] <;> rw [hk] <;> apply rkey_mono <;>
            unfold qdiv
          · exact box.1
          · exact box.2
        · cases hr
    · cases hr
  · rw [if_neg hc] at hr; cases hr

end Core.FloatSound
