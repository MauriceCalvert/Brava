import Lean

/-!
Multiword arithmetic of `standard_source/NetMontgomery/net_montgomery.brava`
at the public ring width.

A residue is a little-endian list of 32-bit limbs. Each loop of the
Brava kernel is transcribed as a recursion over the limbs with
`low_word` as `% radix` and `high_word` or the 32-bit shift as
`/ radix`. The theorems relate each loop to the value of its limbs:

* `addLoop`, `subLoop`: carry and borrow propagation (`add_mod`,
  `subtract_words`);
* `reduce_value`: the masked final subtraction (`reduce`);
* `addMod_value`, `residueSubtract_value`: modular sum and difference;
* `cios_value`: `multiply_words` returns `a * b * radix^(-n) mod m`.
-/
namespace NetCrypto.P256Words

/-- One limb: `low_word` keeps the value modulo `radix`. -/
local notation "radix" => (4294967296 : Nat)

theorem radix_pos : 0 < radix := by decide

/-- Little-endian value of the limbs. -/
def val : List Nat → Nat
  | [] => 0
  | w :: ws => w + radix * val ws

def Limbs (ws : List Nat) : Prop := ∀ w ∈ ws, w < radix

theorem limbs_cons {w : Nat} {ws : List Nat} : Limbs (w :: ws) ↔ w < radix ∧ Limbs ws := by
  simp [Limbs]

theorem val_lt : ∀ (ws : List Nat), Limbs ws → val ws < radix ^ ws.length
  | [], _ => by simp [val]
  | w :: ws, h => by
    rw [limbs_cons] at h
    have ih := val_lt ws h.2
    simp only [val, List.length_cons, Nat.pow_succ]
    have step : radix * (val ws + 1) ≤ radix * radix ^ ws.length := Nat.mul_le_mul_left _ ih
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm radix (radix ^ ws.length)] at step
    have hw := h.1
    omega

/-! ### Carry and borrow loops -/

/-- `add_mod`'s loop: `sum = a + b + carry`, the low word, and the carry. -/
def addLoop : List Nat → List Nat → Nat → List Nat × Nat
  | a :: as, b :: bs, c =>
    let sum := a + b + c
    let rest := addLoop as bs (sum / radix)
    (sum % radix :: rest.1, rest.2)
  | _, _, c => ([], c)

theorem addLoop_value : ∀ (as bs : List Nat) (c : Nat), as.length = bs.length →
    val (addLoop as bs c).1 + radix ^ as.length * (addLoop as bs c).2 = val as + val bs + c
  | [], [], c, _ => by simp [addLoop, val]
  | a :: as, b :: bs, c, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    have ih := addLoop_value as bs ((a + b + c) / radix) h
    simp only [addLoop, val, List.length_cons, Nat.pow_succ]
    have split := Nat.mod_add_div (a + b + c) radix
    rw [Nat.mul_comm (radix ^ as.length) radix, Nat.mul_assoc, Nat.add_assoc, ← Nat.mul_add, ih]
    grind
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h

theorem addLoop_length : ∀ (as bs : List Nat) (c : Nat), as.length = bs.length →
    (addLoop as bs c).1.length = as.length
  | [], [], _, _ => rfl
  | _ :: as, _ :: bs, c, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp [addLoop, addLoop_length as bs _ h]
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h

theorem addLoop_limbs : ∀ (as bs : List Nat) (c : Nat), Limbs (addLoop as bs c).1
  | a :: as, b :: bs, c => by
    simp only [addLoop]
    rw [limbs_cons]
    exact ⟨Nat.mod_lt _ radix_pos, addLoop_limbs as bs _⟩
  | [], _, _ => by simp [addLoop, Limbs]
  | _ :: _, [], _ => by simp [addLoop, Limbs]

/-- `subtract_words`'s loop: `difference = radix + a - b - borrow`,
`borrow = 1 - (difference >> 32)`. -/
def subLoop : List Nat → List Nat → Nat → List Nat × Nat
  | a :: as, b :: bs, borrow =>
    let difference := radix + a - b - borrow
    let rest := subLoop as bs (1 - difference / radix)
    (difference % radix :: rest.1, rest.2)
  | _, _, borrow => ([], borrow)

theorem subLoop_value : ∀ (as bs : List Nat) (borrow : Nat), as.length = bs.length →
    Limbs as → Limbs bs → borrow ≤ 1 →
    val (subLoop as bs borrow).1 + val bs + borrow =
      val as + radix ^ as.length * (subLoop as bs borrow).2 ∧ (subLoop as bs borrow).2 ≤ 1
  | [], [], borrow, _, _, _, hb => by simp [subLoop, val]; omega
  | a :: as, b :: bs, borrow, h, ha, hbs, hb => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    rw [limbs_cons] at ha hbs
    have da : a < radix := ha.1
    have db : b < radix := hbs.1
    have nonneg : b + borrow ≤ radix + a := by omega
    have bound : radix + a - b - borrow < 2 * radix := by omega
    have quot : (radix + a - b - borrow) / radix ≤ 1 := by
      have := (Nat.div_lt_iff_lt_mul radix_pos).mpr (by omega : radix + a - b - borrow < 2 * radix)
      omega
    obtain ⟨ih, ib⟩ := subLoop_value as bs (1 - (radix + a - b - borrow) / radix) h ha.2 hbs.2 (Nat.sub_le 1 _)
    simp only [subLoop, val, List.length_cons, Nat.pow_succ]
    refine ⟨?_, ib⟩
    have split := Nat.mod_add_div (radix + a - b - borrow) radix
    rw [Nat.mul_comm (radix ^ as.length) radix, Nat.mul_assoc]
    -- the word difference and the incoming borrow of the next limb
    have step : (radix + a - b - borrow) % radix + b + borrow =
        a + radix * (1 - (radix + a - b - borrow) / radix) := by
      rcases Nat.lt_or_ge (radix + a - b - borrow) radix with lt | ge
      · have z : (radix + a - b - borrow) / radix = 0 := Nat.div_eq_of_lt lt
        rw [z, Nat.mod_eq_of_lt lt]; omega
      · have o : (radix + a - b - borrow) / radix = 1 := by omega
        rw [o] at split ⊢; omega
    have e : radix * val (subLoop as bs (1 - (radix + a - b - borrow) / radix)).1
        + radix * val bs + radix * (1 - (radix + a - b - borrow) / radix)
        = radix * val as + radix * (radix ^ as.length * (subLoop as bs (1 - (radix + a - b - borrow) / radix)).2) := by
      rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add, ih]
    omega
  | [], _ :: _, _, h, _, _, _ => by simp at h
  | _ :: _, [], _, h, _, _, _ => by simp at h

theorem subLoop_length : ∀ (as bs : List Nat) (b : Nat), as.length = bs.length →
    (subLoop as bs b).1.length = as.length
  | [], [], _, _ => rfl
  | _ :: as, _ :: bs, c, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp [subLoop, subLoop_length as bs _ h]
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h

theorem subLoop_limbs : ∀ (as bs : List Nat) (c : Nat), Limbs (subLoop as bs c).1
  | a :: as, b :: bs, c => by
    simp only [subLoop]
    rw [limbs_cons]
    exact ⟨Nat.mod_lt _ radix_pos, subLoop_limbs as bs _⟩
  | [], _, _ => by simp [subLoop, Limbs]
  | _ :: _, [], _ => by simp [subLoop, Limbs]

/-- With a borrow in, `subLoop` gives the value difference and reports
whether the first operand is below the second. -/
theorem subLoop_spec (as bs : List Nat) (h : as.length = bs.length)
    (ha : Limbs as) (hb : Limbs bs) :
    ((subLoop as bs 0).2 = 0 → val bs ≤ val as ∧ val (subLoop as bs 0).1 = val as - val bs) ∧
    ((subLoop as bs 0).2 = 1 → val as < val bs ∧
      val (subLoop as bs 0).1 = radix ^ as.length + val as - val bs) := by
  obtain ⟨e, b⟩ := subLoop_value as bs 0 h ha hb (by omega)
  have lt := val_lt _ (subLoop_limbs as bs 0)
  rw [subLoop_length as bs 0 h] at lt
  constructor
  · intro z; rw [z] at e; omega
  · intro o; rw [o] at e
    have bl := val_lt bs hb
    rw [← h] at bl
    omega

/-! ### `reduce` -/

/-- One limb of `reduce`: `value xor ((value xor difference) * use)`. -/
def maskedLimb (value difference use : Nat) : Nat := value ^^^ ((value ^^^ difference) * use)

theorem maskedLimb_eq (value difference : Nat) (use : Bool) :
    maskedLimb value difference (if use then 1 else 0) = if use then difference else value := by
  cases use <;> simp [maskedLimb, ← Nat.xor_assoc]

def selectLimbs (values differences : List Nat) (use : Nat) : List Nat :=
  List.zipWith (fun v d => maskedLimb v d use) values differences

@[simp] theorem maskedLimb_zero (v d : Nat) : maskedLimb v d 0 = v := by simp [maskedLimb]
@[simp] theorem maskedLimb_one (v d : Nat) : maskedLimb v d 1 = d := by
  simp [maskedLimb, ← Nat.xor_assoc]

theorem selectLimbs_eq (values differences : List Nat) (use : Bool) :
    selectLimbs values differences (if use then 1 else 0) =
      if use then List.zipWith (fun _ d => d) values differences
      else List.zipWith (fun v _ => v) values differences := by
  cases use <;> simp [selectLimbs]

theorem zipWith_right : ∀ (as bs : List Nat), as.length = bs.length →
    List.zipWith (fun _ d => d) as bs = bs
  | [], [], _ => rfl
  | _ :: as, _ :: bs, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp [zipWith_right as bs h]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem zipWith_left : ∀ (as bs : List Nat), as.length = bs.length →
    List.zipWith (fun v _ => v) as bs = as
  | [], [], _ => rfl
  | _ :: as, _ :: bs, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp [zipWith_left as bs h]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem useBit (h b : Nat) (hh : h ≤ 1) (hb : b ≤ 1) :
    h ||| (1 - b) = if (h = 1 ∨ b = 0) then 1 else 0 := by
  rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl <;>
  rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;> decide

/-- `reduce(value, modulus, high, width)`: subtract once, keep the
difference when the high bit is set or no borrow occurred. -/
def reduce (value modulus : List Nat) (high : Nat) : List Nat :=
  let difference := subLoop value modulus 0
  let use := high ||| (1 - difference.2)
  selectLimbs value difference.1 use

/-- `reduce` gives the complete value modulo `m` below the one-subtraction
bound. -/
theorem reduce_value (value modulus : List Nat) (high : Nat)
    (h : value.length = modulus.length) (hv : Limbs value) (hm : Limbs modulus)
    (hh : high ≤ 1) (pos : 0 < val modulus)
    (bound : val value + high * radix ^ value.length < 2 * val modulus) :
    val (reduce value modulus high) = (val value + high * radix ^ value.length) % val modulus ∧
      (reduce value modulus high).length = value.length ∧ Limbs (reduce value modulus high) := by
  obtain ⟨ok, under⟩ := subLoop_spec value modulus h hv hm
  obtain ⟨_, bb⟩ := subLoop_value value modulus 0 h hv hm (by omega)
  have ml := val_lt modulus hm
  rw [← h] at ml
  have lenD := subLoop_length value modulus 0 h
  have limD := subLoop_limbs value modulus 0
  have useBool := useBit high (subLoop value modulus 0).2 hh bb
  simp only [reduce]
  rw [useBool]
  have sel := selectLimbs_eq value (subLoop value modulus 0).1 (decide (high = 1 ∨ (subLoop value modulus 0).2 = 0))
  simp only [decide_eq_true_eq] at sel
  rw [sel]
  by_cases use : high = 1 ∨ (subLoop value modulus 0).2 = 0
  · simp only [use, ite_true]
    rw [zipWith_right _ _ (by rw [lenD])]
    refine ⟨?_, lenD, limD⟩
    rcases use with h1 | b0
    · -- the high bit: value + radix^n lies in [m, 2m)
      subst h1
      rcases (by omega : (subLoop value modulus 0).2 = 0 ∨ (subLoop value modulus 0).2 = 1) with b0 | b1
      · obtain ⟨le, _⟩ := ok b0
        exfalso
        omega
      · obtain ⟨_, e⟩ := under b1
        rw [e]
        have : val value + 1 * radix ^ value.length - val modulus < val modulus := by omega
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt this]
        omega
    · obtain ⟨le, e⟩ := ok b0
      rcases (by omega : high = 0 ∨ high = 1) with h0 | h1
      · subst h0
        simp only [Nat.zero_mul, Nat.add_zero]
        rw [e, Nat.mod_eq_sub_mod le, Nat.mod_eq_of_lt (by omega)]
      · subst h1
        exfalso
        omega
  · simp only [use, ite_false]
    rw [zipWith_left _ _ (by rw [lenD])]
    refine ⟨?_, rfl, hv⟩
    have b1 : (subLoop value modulus 0).2 = 1 := by omega
    have h0 : high = 0 := by omega
    subst h0
    obtain ⟨lt, _⟩ := under b1
    simp [Nat.mod_eq_of_lt lt]

/-! ### Modular sum and difference -/

/-- `add_mod(a, b, modulus, width)`. -/
def addMod (a b modulus : List Nat) : List Nat :=
  let sum := addLoop a b 0
  reduce sum.1 modulus sum.2

theorem addMod_value (a b modulus : List Nat)
    (ha : a.length = modulus.length) (hb : b.length = modulus.length)
    (la : Limbs a) (lb : Limbs b) (lm : Limbs modulus) (pos : 0 < val modulus)
    (ra : val a < val modulus) (rb : val b < val modulus) :
    val (addMod a b modulus) = (val a + val b) % val modulus ∧
      (addMod a b modulus).length = modulus.length ∧ Limbs (addMod a b modulus) := by
  have e := addLoop_value a b 0 (by omega)
  have len := addLoop_length a b 0 (by omega)
  have lim := addLoop_limbs a b 0
  have sl := val_lt _ lim
  have al := val_lt a la
  have bl := val_lt b lb
  have ml := val_lt modulus lm
  rw [len] at sl
  rw [ha] at al sl
  rw [hb] at bl
  have carry : (addLoop a b 0).2 ≤ 1 := by
    rcases Nat.lt_or_ge (addLoop a b 0).2 2 with lt | ge
    · omega
    · have : radix ^ a.length * 2 ≤ radix ^ a.length * (addLoop a b 0).2 :=
        Nat.mul_le_mul_left _ ge
      rw [ha] at this e
      omega
  obtain ⟨v, l, lim'⟩ := reduce_value (addLoop a b 0).1 modulus (addLoop a b 0).2
    (by rw [len, ha]) lim lm carry pos (by rw [len, Nat.mul_comm]; omega)
  simp only [addMod]
  refine ⟨?_, by rw [l, len, ha], lim'⟩
  rw [v, len, Nat.mul_comm]
  congr 1

/-- `residue_subtract`: the difference, then the modulus added back
under the borrow. -/
def residueSubtract (a b modulus : List Nat) : List Nat :=
  let difference := subLoop a b 0
  (addLoop difference.1 (modulus.map (· * difference.2)) 0).1

theorem map_mul_one (ws : List Nat) : ws.map (· * 1) = ws := by simp

theorem val_map_zero : ∀ (ws : List Nat), val (ws.map (· * 0)) = 0
  | [] => rfl
  | _ :: ws => by
    simp only [List.map_cons, val]
    rw [val_map_zero ws]
    simp

theorem residueSubtract_value (a b modulus : List Nat)
    (ha : a.length = modulus.length) (hb : b.length = modulus.length)
    (la : Limbs a) (lb : Limbs b) (lm : Limbs modulus)
    (ra : val a < val modulus) (rb : val b < val modulus) :
    val (residueSubtract a b modulus) = (val a + val modulus - val b) % val modulus ∧
      (residueSubtract a b modulus).length = modulus.length ∧ Limbs (residueSubtract a b modulus) := by
  obtain ⟨ok, under⟩ := subLoop_spec a b (by omega) la lb
  have lenD := subLoop_length a b 0 (by omega)
  have limD := subLoop_limbs a b 0
  obtain ⟨_, bb⟩ := subLoop_value a b 0 (by omega) la lb (by omega)
  have ml := val_lt modulus lm
  simp only [residueSubtract]
  refine ⟨?_, ?_, addLoop_limbs _ _ _⟩
  · rcases (by omega : (subLoop a b 0).2 = 0 ∨ (subLoop a b 0).2 = 1) with b0 | b1
    · obtain ⟨le, e⟩ := ok b0
      have s := addLoop_value (subLoop a b 0).1 (modulus.map (· * (subLoop a b 0).2)) 0
        (by simp; omega)
      rw [b0, val_map_zero] at s
      rw [b0]
      have dl := val_lt _ limD
      rw [lenD, ha] at dl
      have c0 : (addLoop (subLoop a b 0).1 (List.map (fun x => x * 0) modulus) 0).2 = 0 := by
        rcases Nat.eq_zero_or_pos (addLoop (subLoop a b 0).1 (List.map (fun x => x * 0) modulus) 0).2 with z | p
        · exact z
        · have : radix ^ (subLoop a b 0).1.length ≤
              radix ^ (subLoop a b 0).1.length * (addLoop (subLoop a b 0).1 (List.map (fun x => x * 0) modulus) 0).2 :=
            Nat.le_mul_of_pos_right _ p
          rw [lenD, ha] at this
          rw [lenD, ha] at s
          omega
      rw [c0] at s
      have : val a + val modulus - val b = (val a - val b) + val modulus := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · obtain ⟨lt, e⟩ := under b1
      have s := addLoop_value (subLoop a b 0).1 (modulus.map (· * (subLoop a b 0).2)) 0
        (by simp; omega)
      rw [b1, map_mul_one] at s
      rw [b1, map_mul_one]
      rw [lenD, e] at s
      have sl := val_lt _ (addLoop_limbs (subLoop a b 0).1 modulus 0)
      rw [addLoop_length _ _ _ (by rw [lenD]; omega), lenD] at sl
      have c1 : (addLoop (subLoop a b 0).1 modulus 0).2 = 1 := by
        rcases (by omega : (addLoop (subLoop a b 0).1 modulus 0).2 = 0 ∨
            (addLoop (subLoop a b 0).1 modulus 0).2 = 1 ∨ (addLoop (subLoop a b 0).1 modulus 0).2 ≥ 2) with z | o | g
        · rw [z] at s; omega
        · exact o
        · have : radix ^ a.length * 2 ≤ radix ^ a.length * (addLoop (subLoop a b 0).1 modulus 0).2 :=
            Nat.mul_le_mul_left _ g
          rw [ha] at this s; omega
      rw [c1] at s
      rw [Nat.mod_eq_of_lt (by omega)]
      rw [ha] at s
      omega
  · rw [addLoop_length _ _ _ (by simp; omega), lenD, ha]

/-! ### Montgomery multiplication -/

/-- The multiply pass of one row: `total = left * outer + result + carry`. -/
def mulRow : List Nat → Nat → List Nat → Nat → List Nat × Nat
  | l :: ls, outer, r :: rs, c =>
    let total := l * outer + r + c
    let rest := mulRow ls outer rs (total / radix)
    (total % radix :: rest.1, rest.2)
  | _, _, _, c => ([], c)

theorem mulRow_value : ∀ (ls : List Nat) (outer : Nat) (rs : List Nat) (c : Nat),
    ls.length = rs.length →
    val (mulRow ls outer rs c).1 + radix ^ ls.length * (mulRow ls outer rs c).2 =
      val rs + outer * val ls + c
  | [], _, [], c, _ => by simp [mulRow, val]
  | l :: ls, outer, r :: rs, c, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    have ih := mulRow_value ls outer rs ((l * outer + r + c) / radix) h
    simp only [mulRow, val, List.length_cons, Nat.pow_succ]
    have split := Nat.mod_add_div (l * outer + r + c) radix
    rw [Nat.mul_comm (radix ^ ls.length) radix, Nat.mul_assoc, Nat.add_assoc, ← Nat.mul_add, ih]
    grind
  | [], _, _ :: _, _, h => by simp at h
  | _ :: _, _, [], _, h => by simp at h

theorem mulRow_length : ∀ (ls : List Nat) (o : Nat) (rs : List Nat) (c : Nat), ls.length = rs.length →
    (mulRow ls o rs c).1.length = ls.length
  | [], _, [], _, _ => rfl
  | _ :: ls, o, _ :: rs, c, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp [mulRow, mulRow_length ls o rs _ h]
  | [], _, _ :: _, _, h => by simp at h
  | _ :: _, _, [], _, h => by simp at h

theorem mulRow_limbs : ∀ (ls : List Nat) (o : Nat) (rs : List Nat) (c : Nat), Limbs (mulRow ls o rs c).1
  | l :: ls, o, r :: rs, c => by
    simp only [mulRow]; rw [limbs_cons]
    exact ⟨Nat.mod_lt _ radix_pos, mulRow_limbs ls o rs _⟩
  | [], _, _, _ => by simp [mulRow, Limbs]
  | _ :: _, _, [], _ => by simp [mulRow, Limbs]

/-- One row of `multiply_words`: the multiply pass, the reduction factor
from the first limb, the reduction pass whose first low word is
discarded, and the combined top limb with its one-bit upper limb. -/
def row (factor : Nat) (modulus left : List Nat) (state : List Nat × Nat) (outer : Nat) :
    List Nat × Nat :=
  let multiplied := mulRow left outer state.1 0
  let extra := state.2 + multiplied.2
  let reduction := (multiplied.1.headD 0 * factor) % radix
  let reduced := mulRow modulus reduction multiplied.1 0
  let combined := extra + reduced.2
  (reduced.1.tail ++ [combined % radix], (combined / radix) &&& 1)

def zeros (n : Nat) : List Nat := List.replicate n 0

/-- `multiply_words(ring, lhs, rhs, width)` with operands already fitted
to the width. -/
def multiplyWords (factor : Nat) (modulus left right : List Nat) : List Nat :=
  let final := right.foldl (row factor modulus left) (zeros modulus.length, 0)
  reduce final.1 modulus final.2

theorem val_zeros : ∀ n, val (zeros n) = 0
  | 0 => rfl
  | n + 1 => by
    simp only [zeros, List.replicate_succ, val]
    rw [show List.replicate n 0 = zeros n from rfl, val_zeros n]

theorem val_append_single : ∀ (ws : List Nat) (w : Nat),
    val (ws ++ [w]) = val ws + radix ^ ws.length * w
  | [], w => by simp [val]
  | x :: ws, w => by
    simp only [List.cons_append, val, List.length_cons, Nat.pow_succ, val_append_single ws w]
    grind

/-- The discarded low word of the reduction pass is zero. -/
theorem reduction_low_zero (low m0 factor : Nat) (inverse : (factor * m0) % radix = radix - 1) :
    (m0 * ((low * factor) % radix) + low) % radix = 0 := by
  rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have : (m0 * (low * factor) % radix + low % radix) % radix = (low * (factor * m0 + 1)) % radix := by
    rw [Nat.mul_add, Nat.mul_one, Nat.add_mod (low * (factor * m0)), ← Nat.mul_assoc low factor m0]
    grind
  rw [this, Nat.mul_mod, Nat.add_mod, inverse]
  have : (radix - 1 + 1 % radix) % radix = 0 := by decide
  rw [this]; simp

/-- One row of the loop. `T = value + upper * radix^n` satisfies
`T' * radix = T + outer * A + q * M` and stays below `2M`. -/
theorem row_value (factor : Nat) (modulus left : List Nat) (res : List Nat) (upper outer : Nat)
    (n : Nat) (hn : 0 < n) (lm : modulus.length = n) (ll : left.length = n) (lr : res.length = n)
    (limM : Limbs modulus) (limL : Limbs left) (limR : Limbs res) (lo : outer < radix)
    (inverse : (factor * modulus.headD 0) % radix = radix - 1)
    (ra : val left < val modulus) (rt : val res + upper * radix ^ n < 2 * val modulus) :
    let next := row factor modulus left (res, upper) outer
    ∃ q, q < radix ∧
      (val next.1 + next.2 * radix ^ n) * radix =
        val res + upper * radix ^ n + outer * val left + q * val modulus ∧
      val next.1 + next.2 * radix ^ n < 2 * val modulus ∧
      next.1.length = n ∧ Limbs next.1 ∧ next.2 ≤ 1 := by
  intro next
  -- the multiply pass
  have mv := mulRow_value left outer res 0 (by omega)
  have ml := mulRow_length left outer res 0 (by omega)
  have mlim := mulRow_limbs left outer res 0
  generalize hm : mulRow left outer res 0 = multiplied at mv ml mlim
  -- the reduction pass
  generalize hq : (multiplied.1.headD 0 * factor) % radix = q
  have qlt : q < radix := by rw [← hq]; exact Nat.mod_lt _ radix_pos
  have rv := mulRow_value modulus q multiplied.1 0 (by omega)
  have rl := mulRow_length modulus q multiplied.1 0 (by omega)
  have rlim := mulRow_limbs modulus q multiplied.1 0
  generalize hr : mulRow modulus q multiplied.1 0 = reduced at rv rl rlim
  -- the first low word of the reduction pass vanishes
  obtain ⟨m0, ms, hms⟩ : ∃ m0 ms, modulus = m0 :: ms := by
    cases modulus with
    | nil => simp at lm; omega
    | cons m0 ms => exact ⟨m0, ms, rfl⟩
  obtain ⟨r0, rs, hrs⟩ : ∃ r0 rs, multiplied.1 = r0 :: rs := by
    cases h : multiplied.1 with
    | nil => rw [h] at ml; simp at ml; omega
    | cons r0 rs => exact ⟨r0, rs, rfl⟩
  have low : reduced.1.headD 0 = 0 ∧ reduced.1.tail.length = n - 1 ∧
      val reduced.1 = radix * val reduced.1.tail := by
    rw [← hr, hms, hrs]
    subst hms
    simp only [List.headD_cons] at inverse
    rw [hrs] at hq
    simp only [List.headD_cons] at hq
    simp only [mulRow, List.headD_cons, List.tail_cons, val, Nat.add_zero]
    refine ⟨?_, ?_, ?_⟩
    · rw [← hq, reduction_low_zero r0 m0 factor inverse]
    · rw [mulRow_length]; simp at lm ml; rw [hrs] at ml; simp at ml; omega
      simp at lm ml; rw [hrs] at ml; simp at ml; omega
    · rw [← hq, reduction_low_zero r0 m0 factor inverse]; simp
  obtain ⟨_, tl, tv⟩ := low
  -- the state after the row
  have nextEq : next = (reduced.1.tail ++ [(upper + multiplied.2 + reduced.2) % radix],
      ((upper + multiplied.2 + reduced.2) / radix) &&& 1) := by
    simp only [next, row, hm, hq, hr]
  have Mlt := val_lt modulus limM
  rw [lm] at Mlt
  have Llt := val_lt left limL
  rw [ll] at Llt
  have pow : radix ^ n = radix * radix ^ (n - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  -- exact value with the unmasked upper limb
  have exact : (val reduced.1.tail + radix ^ (n - 1) * (upper + multiplied.2 + reduced.2)) * radix =
      val res + upper * radix ^ n + outer * val left + q * val modulus := by
    rw [ll] at mv
    rw [lm] at rv
    have e1 : val reduced.1 + radix ^ n * reduced.2 = val multiplied.1 + q * val modulus + 0 := by
      rw [rv]
    rw [tv] at e1
    rw [pow] at e1 mv ⊢
    grind
  -- the bound: T' < 2M
  have below : val reduced.1.tail + radix ^ (n - 1) * (upper + multiplied.2 + reduced.2) < 2 * val modulus := by
    have hT : (val reduced.1.tail + radix ^ (n - 1) * (upper + multiplied.2 + reduced.2)) * radix <
        2 * val modulus * radix := by
      rw [exact]
      have a1 : outer * val left ≤ (radix - 1) * val modulus := by
        have := Nat.mul_le_mul (by omega : outer ≤ radix - 1) (by omega : val left ≤ val modulus)
        exact this
      have a2 : q * val modulus ≤ (radix - 1) * val modulus :=
        Nat.mul_le_mul_right _ (by omega)
      have r1 : (radix - 1) * val modulus + val modulus = radix * val modulus := by
        rw [Nat.sub_mul, Nat.one_mul]; have := Nat.le_mul_of_pos_left (val modulus) radix_pos; omega
      rw [Nat.mul_comm 2 (val modulus), Nat.mul_assoc, Nat.mul_comm 2 radix, ← Nat.mul_assoc,
        Nat.mul_comm (val modulus) radix]
      omega
    exact Nat.lt_of_mul_lt_mul_right hT
  have tailLimbs : Limbs reduced.1.tail := by
    intro w hw; exact rlim w (List.mem_of_mem_tail hw)
  have tlt := val_lt _ tailLimbs
  rw [tl] at tlt
  have top : (upper + multiplied.2 + reduced.2) / radix ≤ 1 := by
    have : radix ^ (n - 1) * (upper + multiplied.2 + reduced.2) < 2 * radix ^ n := by omega
    rw [pow] at this
    have h2 : upper + multiplied.2 + reduced.2 < 2 * radix := by
      have p := Nat.pow_pos (n := n - 1) radix_pos
      have : radix ^ (n - 1) * (upper + multiplied.2 + reduced.2) < radix ^ (n - 1) * (2 * radix) := by
        rw [Nat.mul_comm 2 radix, ← Nat.mul_assoc, Nat.mul_comm (radix ^ (n - 1)) radix,
          Nat.mul_assoc, Nat.mul_comm (radix ^ (n - 1)) 2, ← Nat.mul_assoc, Nat.mul_comm radix 2]
        omega
      exact Nat.lt_of_mul_lt_mul_left this
    have := (Nat.div_lt_iff_lt_mul radix_pos).mpr h2
    omega
  have mask : ((upper + multiplied.2 + reduced.2) / radix) &&& 1 = (upper + multiplied.2 + reduced.2) / radix := by
    rcases (by omega : (upper + multiplied.2 + reduced.2) / radix = 0 ∨
        (upper + multiplied.2 + reduced.2) / radix = 1) with z | o
    · rw [z]; rfl
    · rw [o]; rfl
  have newVal : val (reduced.1.tail ++ [(upper + multiplied.2 + reduced.2) % radix]) +
      ((upper + multiplied.2 + reduced.2) / radix) * radix ^ n =
      val reduced.1.tail + radix ^ (n - 1) * (upper + multiplied.2 + reduced.2) := by
    rw [val_append_single, tl, pow]
    have split := Nat.mod_add_div (upper + multiplied.2 + reduced.2) radix
    grind
  refine ⟨q, qlt, ?_, ?_, ?_, ?_, ?_⟩
  · rw [nextEq]; simp only; rw [mask, newVal, exact]
  · rw [nextEq]; simp only; rw [mask, newVal]; exact below
  · rw [nextEq]; simp [tl]; omega
  · rw [nextEq]
    intro w hw
    simp only [List.mem_append, List.mem_singleton] at hw
    rcases hw with t | e
    · exact tailLimbs w t
    · rw [e]; exact Nat.mod_lt _ radix_pos
  · rw [nextEq]; simp only; rw [mask]; exact top

/-- Congruence modulo `m`, stated without subtraction. -/
def Congruent (m a b : Nat) : Prop := ∃ c d, a + m * c = b + m * d

/-- `multiply_words` returns the Montgomery product: the result is a
canonical residue and `result * radix^n ≡ A * B (mod M)`. -/
theorem multiplyWords_value (factor : Nat) (modulus left right : List Nat) (n : Nat)
    (hn : 0 < n) (lm : modulus.length = n) (ll : left.length = n) (lr : right.length = n)
    (limM : Limbs modulus) (limL : Limbs left) (limR : Limbs right)
    (inverse : (factor * modulus.headD 0) % radix = radix - 1) (pos : 0 < val modulus)
    (ra : val left < val modulus) :
    let result := multiplyWords factor modulus left right
    val result < val modulus ∧ result.length = n ∧ Limbs result ∧
      Congruent (val modulus) (val result * radix ^ n) (val left * val right) := by
  intro result
  -- invariant over the remaining limbs of the right operand
  have loop : ∀ (post : List Nat) (st : List Nat × Nat) (k P Q : Nat), Limbs post →
      st.1.length = n → Limbs st.1 → st.2 ≤ 1 → val st.1 + st.2 * radix ^ n < 2 * val modulus →
      (val st.1 + st.2 * radix ^ n) * radix ^ k = val left * P + val modulus * Q →
      let fin := post.foldl (row factor modulus left) st
      fin.1.length = n ∧ Limbs fin.1 ∧ fin.2 ≤ 1 ∧ val fin.1 + fin.2 * radix ^ n < 2 * val modulus ∧
      ∃ Q', (val fin.1 + fin.2 * radix ^ n) * radix ^ (k + post.length) =
        val left * (P + radix ^ k * val post) + val modulus * Q' := by
    intro post
    induction post with
    | nil =>
      intro st k P Q _ len lim up bnd eq
      simp only [List.foldl_nil, List.length_nil, Nat.add_zero, val, Nat.mul_zero]
      exact ⟨len, lim, up, bnd, Q, eq⟩
    | cons outer post ih =>
      intro st k P Q lp len lim up bnd eq
      rw [limbs_cons] at lp
      obtain ⟨res, upper⟩ := st
      simp only at len lim up bnd eq
      obtain ⟨q, _, rowEq, rowBnd, rowLen, rowLim, rowUp⟩ :=
        row_value factor modulus left res upper outer n hn lm ll len limM limL lim lp.1 inverse ra bnd
      have eq' : (val (row factor modulus left (res, upper) outer).1 +
          (row factor modulus left (res, upper) outer).2 * radix ^ n) * radix ^ (k + 1) =
          val left * (P + radix ^ k * outer) + val modulus * (Q + q * radix ^ k) := by
        rw [Nat.pow_succ, Nat.mul_comm (radix ^ k) radix, ← Nat.mul_assoc, rowEq]
        grind
      obtain ⟨len', lim', up', bnd', Q', fin⟩ :=
        ih _ (k + 1) (P + radix ^ k * outer) (Q + q * radix ^ k) lp.2 rowLen rowLim rowUp rowBnd eq'
      simp only [List.foldl_cons, List.length_cons]
      refine ⟨len', lim', up', bnd', Q', ?_⟩
      have shape : k + (post.length + 1) = k + 1 + post.length := by omega
      rw [shape, fin]
      simp only [val, Nat.pow_succ]
      grind
  have start := loop right (zeros n, 0) 0 0 0 limR (by simp [zeros])
    (by intro w h; rw [show zeros n = List.replicate n 0 from rfl] at h
        rw [List.eq_of_mem_replicate h]; exact radix_pos)
    (by omega) (by rw [val_zeros]; omega) (by rw [val_zeros]; simp)
  obtain ⟨len, lim, up, bnd, Q, eq⟩ := start
  generalize hs : right.foldl (row factor modulus left) (zeros n, 0) = st at len lim up bnd eq
  obtain ⟨res, upper⟩ := st
  simp only at len lim up bnd eq
  obtain ⟨rv, rl, rlim⟩ := reduce_value res modulus upper (by omega) lim limM up pos (by rw [len]; exact bnd)
  have resultEq : result = reduce res modulus upper := by
    simp only [result, multiplyWords, lm, hs]
  rw [resultEq]
  refine ⟨?_, by rw [rl, len], rlim, ?_⟩
  · rw [rv]; exact Nat.mod_lt _ pos
  · rw [rv, len]
    rw [lr, Nat.zero_add, Nat.pow_zero, Nat.one_mul, Nat.zero_add] at eq
    refine ⟨(val res + upper * radix ^ n) / val modulus * radix ^ n, Q, ?_⟩
    have split := Nat.mod_add_div (val res + upper * radix ^ n) (val modulus)
    rw [← eq]
    grind

end NetCrypto.P256Words
