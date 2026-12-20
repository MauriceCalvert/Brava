import NetCrypto.Field25519Carry
import NetCrypto.Field25519Power
import NetCrypto.WordLemmas

/-!
The Brava field arithmetic modulo `p = 2^255 - 19`
(`standard_source/Field25519/field_25519.brava`) as a Lean model, and the
proofs that each operation computes its mathematical counterpart on the
value `fv v = Σ limb_at(v, i+1) · 2^(16 i)` modulo `p`.

Each definition transcribes one Brava function (or one loop body of it).
A `for i in a..b` loop is a `foldl` over `List.range' a (b - a + 1)`, a
`for x in xs` loop a `foldl` over `xs`, and a `while` loop is `loopWhile`
with a fuel the proofs show to be enough (each iteration appends one limb,
so the loop stops by its own test). Brava's 1-based `xs[k]` is
`xs.getD (k - 1) 0`, `xs[k] = e` is `xs.set (k - 1) e`, and `get(xs, k)`
is `xs[k - 1]?`. `tools/check_ed25519.py` pins the Brava statements and
proves the translated expressions equal to these definitions
(`Ed25519Source.lean`).

The value `fv` reads every limb through `limb_at`, which masks it to 16
bits, so every theorem here holds for every list of naturals: no
invariant on the representation is assumed.

Main theorems: `carryLimbs_eq` (the three carry passes are the
`Field25519Carry` model), `fv_fieldAdd`, `fv_fieldSubtract`,
`fv_fieldMultiply`, `toF_fieldInverse`, `fv_fieldConstant`,
`fv_decodeFixed`, `encodeField_eq` (the encoding is the 32 little-endian
octets of `fv v mod p`), `swapFields_eq`.
-/
namespace NetCrypto.Field25519Impl
open NetCrypto.Field25519

/-! ### The Brava functions -/

/-- A `while` loop with fuel. -/
def loopWhile {σ : Type} (cond : σ → Bool) (step : σ → σ) : Nat → σ → σ
  | 0, s => s
  | n + 1, s => if cond s then loopWhile cond step n (step s) else s

/-- `limb_at`: `get(value.limbs, index)` masked to 16 bits, else 0. -/
def limbAt (v : List Nat) (index : Nat) : Nat :=
  match v[index - 1]? with
  | some word => word &&& 65535
  | none => 0

/-- `field_constant`. -/
def fieldConstant (value : Nat) : List Nat := [value, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- One iteration of `decode_fixed_field`'s loop. -/
def decodeStep (bytes limbs : List Nat) (i : Nat) : List Nat :=
  let location := i * 2 + 1
  let value := bytes.getD (location - 1) 0 + bytes.getD (location + 1 - 1) 0 * 256
  let value := if i = 16 - 1 then value &&& 32767 else value
  limbs ++ [value]

/-- `decode_fixed_field`. -/
def decodeFixed (bytes : List Nat) : List Nat := (List.range' 0 16).foldl (decodeStep bytes) []

/-- `decode_field`. -/
def decodeField (bytes : List Nat) : Option (List Nat) :=
  if bytes.length ≠ 32 then none else some (decodeFixed bytes)

/-- One step `i` of the inner loop of a carry pass. -/
def carryStep (digits : List Nat) (i : Nat) : List Nat :=
  let carry := (digits.getD (i - 1) 0 &&& 281474976710655) >>> 16
  let digits := digits.set (i - 1) (digits.getD (i - 1) 0 &&& 65535)
  digits.set (i + 1 - 1) ((digits.getD (i + 1 - 1) 0 &&& 281474976710655) + carry)

/-- One carry pass: limbs 1..15, then the fold of the top carry times 38. -/
def carryRound (digits : List Nat) : List Nat :=
  let digits := (List.range' 1 15).foldl carryStep digits
  let carry := (digits.getD (16 - 1) 0 &&& 281474976710655) >>> 16
  let digits := digits.set (16 - 1) (digits.getD (16 - 1) 0 &&& 65535)
  digits.set (1 - 1) ((digits.getD (1 - 1) 0 &&& 281474976710655) + carry * 38)

/-- `carry_limbs`: three passes, then every word masked to 16 bits. -/
def carryLimbs (words : List Nat) : List Nat :=
  let digits := (List.range' 1 3).foldl (fun digits _ => carryRound digits) words
  digits.foldl (fun result word => result ++ [word &&& 65535]) []

/-- One iteration of `field_add`'s loop. -/
def addStep (left right sum : List Nat) : List Nat :=
  let index := sum.length + 1
  sum ++ [limbAt left index + limbAt right index]

/-- `field_add`. -/
def fieldAdd (left right : List Nat) : List Nat :=
  carryLimbs (loopWhile (fun sum => decide (sum.length < 16)) (addStep left right) 16 [])

/-- One iteration of `field_subtract`'s loop. -/
def subStep (left right difference : List Nat) : List Nat :=
  let index := difference.length + 1
  difference ++ [limbAt left index + 2 * 65535 - limbAt right index]

/-- `field_subtract`: the low limb is padded with `2 (2^16 - 38)`, the others with `2 (2^16 - 1)`. -/
def fieldSubtract (left right : List Nat) : List Nat :=
  let low := 2 * (65536 - 38)
  carryLimbs (loopWhile (fun difference => decide (difference.length < 16)) (subStep left right) 16
    ([] ++ [limbAt left 1 + low - limbAt right 1]))

/-- One step `j` of the inner loop of `field_multiply`. -/
def mulCell (right : List Nat) (first i : Nat) (product : List Nat) (j : Nat) : List Nat :=
  let second := limbAt right j
  let index := i + j - 1
  let term := first * second
  let index' := if index > 16 then index - 16 else index
  let term' := if index > 16 then term * 38 else term
  product.set (index' - 1) ((product.getD (index' - 1) 0 &&& 281474976710655) + term')

/-- One step `i` of the outer loop of `field_multiply`. -/
def mulRow (left right product : List Nat) (i : Nat) : List Nat :=
  let first := limbAt left i
  (List.range' 1 16).foldl (mulCell right first i) product

/-- `field_multiply`. -/
def fieldMultiply (left right : List Nat) : List Nat :=
  carryLimbs ((List.range' 1 16).foldl (mulRow left right) [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])

/-- `field_square`. -/
def fieldSquare (value : List Nat) : List Nat := fieldMultiply value value

/-- One step of `field_inverse`'s loop. -/
def invStep (value result : List Nat) (step : Nat) : List Nat :=
  let bit := 255 - 1 - step
  let result := fieldSquare result
  if bit ≥ 8 ∨ (235 >>> bit) &&& 1 = 1 then fieldMultiply result value else result

/-- `field_inverse`: the fixed exponent `p - 2`. -/
def fieldInverse (value : List Nat) : List Nat :=
  (List.range' 0 255).foldl (invStep value) (fieldConstant 1)

/-- One step of `swap_fields`' loop. -/
def swapStep (left right : List Nat) (mask : Nat) (st : List Nat × List Nat) (i : Nat) : List Nat × List Nat :=
  let difference := (limbAt left i ^^^ limbAt right i) &&& mask
  (st.1 ++ [limbAt left i ^^^ difference], st.2 ++ [limbAt right i ^^^ difference])

/-- `swap_fields`. -/
def swapFields (left right : List Nat) (flag : Nat) : List Nat × List Nat :=
  let mask := (65535 * flag) &&& 65535
  (List.range' 1 16).foldl (swapStep left right mask) ([], [])

/-- One iteration of `fold_top`'s loop (its `case` on the index). -/
def foldStep (value folded : List Nat) : List Nat :=
  let index := folded.length + 1
  let word := limbAt value index
  if index = 1 then folded ++ [word + 19 * (limbAt value 16 >>> 15)]
  else if index = 16 then folded ++ [word &&& 32767]
  else folded ++ [word]

/-- `fold_top`. -/
def foldTop (value : List Nat) : List Nat :=
  carryLimbs (loopWhile (fun folded => decide (folded.length < 16)) (foldStep value) 16 [])

/-- One step of `encode_field`'s output loop. -/
def encodeStep (chosen bytes : List Nat) (i : Nat) : List Nat :=
  let limb := limbAt chosen i
  let limb := if i = 16 then limb &&& 32767 else limb
  bytes ++ [limb &&& 255] ++ [limb >>> 8]

/-- `encode_field`. -/
def encodeField (value : List Nat) : List Nat :=
  let folded := foldTop (foldTop value)
  let reduced := fieldAdd folded (fieldConstant 19)
  let abovePrime := limbAt reduced 16 >>> 15
  let chosen := (swapFields folded reduced abovePrime).1
  (List.range' 1 16).foldl (encodeStep chosen) []


/-! ### List lemmas -/

theorem getD_lt {l : List Nat} {k : Nat} (d : Nat) (h : k < l.length) : l.getD k d = l[k] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

theorem getD_ge {l : List Nat} {k : Nat} (d : Nat) (h : l.length ≤ k) : l.getD k d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl

theorem getD_set_self {l : List Nat} {k : Nat} (a d : Nat) (h : k < l.length) : (l.set k a).getD k d = a := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self h]; rfl

/-! ### Masks and shifts on bounded words -/

theorem acc_mask {x : Nat} (h : x < 2 ^ 48) : x &&& 281474976710655 = x := by
  have e : (281474976710655 : Nat) = 2 ^ 48 - 1 := by decide
  rw [e, WordLemmas.mask_eq_mod, Nat.mod_eq_of_lt h]

theorem limb_mask (x : Nat) : x &&& 65535 = x % radix := by
  have e : (65535 : Nat) = 2 ^ 16 - 1 := by decide
  rw [e, WordLemmas.mask_eq_mod]; rfl

theorem shr16 (x : Nat) : x >>> 16 = x / radix := WordLemmas.shr_eq_div x 16

theorem bound_lt_acc : 2 * productLimbBound < 2 ^ 48 := by decide

theorem carryBound_le : carryBound ≤ productLimbBound := by decide

theorem carry_le {x : Nat} (h : x ≤ 2 * productLimbBound) : x / radix ≤ carryBound :=
  Nat.div_le_div_right h

/-! ### One carry pass is `Field25519.carryPass` -/

theorem carryStep_cons (x : Nat) (t : List Nat) (i : Nat) :
    carryStep (x :: t) (i + 2) = x :: carryStep t (i + 1) := by
  simp [carryStep, List.getD_cons_succ, List.set_cons_succ]

theorem foldl_carryStep_cons (x : Nat) (m k : Nat) (t : List Nat) :
    (List.range' (k + 2) m).foldl carryStep (x :: t) = x :: (List.range' (k + 1) m).foldl carryStep t := by
  induction m generalizing k t with
  | zero => rfl
  | succ m ih =>
    rw [List.range'_succ, List.range'_succ, List.foldl_cons, List.foldl_cons, carryStep_cons]
    have := ih (k + 1) (carryStep t (k + 1))
    simpa [Nat.add_assoc] using this

theorem carryStep_first {a b : Nat} (t : List Nat) (ha : a < 2 ^ 48) (hb : b < 2 ^ 48) :
    carryStep (a :: b :: t) 1 = a % radix :: (b + a / radix) :: t := by
  simp [carryStep, acc_mask ha, acc_mask hb, limb_mask, shr16]

/-- The fifteen steps of a pass leave `propagate`'s digits, except that the
last digit keeps the outgoing carry. -/
theorem carrySteps_propagate (rest : List Nat) (l c : Nat) (hl : l ≤ productLimbBound)
    (hc : c ≤ carryBound) (hr : ∀ x ∈ rest, x ≤ productLimbBound) :
    (List.range' 1 rest.length).foldl carryStep ((l + c) :: rest) =
      (propagate c (l :: rest)).1.set rest.length
        ((propagate c (l :: rest)).1.getD rest.length 0 + radix * (propagate c (l :: rest)).2) := by
  induction rest generalizing l c with
  | nil =>
    simp only [List.length_nil, List.range'_zero, List.foldl_nil, propagate, List.set_cons_zero,
      List.getD_cons_zero]
    congr 1
    have := Nat.mod_add_div (l + c) radix
    omega
  | cons m rest ih =>
    have hm : m ≤ productLimbBound := hr m (by simp)
    have hlc : l + c ≤ 2 * productLimbBound := by have := carryBound_le; omega
    have hb := bound_lt_acc
    rw [List.length_cons, List.range'_succ, List.foldl_cons,
      carryStep_first rest (by omega) (by omega)]
    have shift := foldl_carryStep_cons ((l + c) % radix) rest.length 0 ((m + (l + c) / radix) :: rest)
    simp only [Nat.zero_add] at shift
    rw [shift, ih m ((l + c) / radix) hm (carry_le hlc) (fun x hx => hr x (List.mem_cons_of_mem _ hx))]
    simp [propagate, List.set_cons_succ, List.getD_cons_succ]

theorem propagate_digit_lt (c : Nat) (limbs : List Nat) (k : Nat) :
    (propagate c limbs).1.getD k 0 < radix := by
  by_cases h : k < (propagate c limbs).1.length
  · rw [getD_lt _ h]
    exact propagate_fits c limbs _ (List.getElem_mem h)
  · rw [getD_ge _ (by omega)]; decide

/-- Every digit of `propagate` stays below the carry width (for the high carry). -/
theorem propagate_high_le (limbs : List Nat) (c : Nat) (hc : c ≤ carryBound)
    (h : ∀ x ∈ limbs, x ≤ productLimbBound) : (propagate c limbs).2 ≤ carryBound := by
  induction limbs generalizing c with
  | nil => exact hc
  | cons l rest ih =>
    have hl := h l (by simp)
    have := carryBound_le
    exact ih _ (carry_le (by omega)) (fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem carryRound_eq (digits : List Nat) (len : digits.length = limbCount)
    (h : ∀ x ∈ digits, x ≤ productLimbBound) : carryRound digits = carryPass digits := by
  obtain ⟨l, rest, rfl⟩ : ∃ l rest, digits = l :: rest := by
    cases digits with
    | nil => simp [limbCount] at len
    | cons l rest => exact ⟨l, rest, rfl⟩
  have rl : rest.length = 15 := by simp [limbCount] at len; omega
  have hl := h l (by simp)
  have hr : ∀ x ∈ rest, x ≤ productLimbBound := fun x hx => h x (List.mem_cons_of_mem _ hx)
  have steps := carrySteps_propagate rest l 0 hl (Nat.zero_le _) hr
  rw [Nat.add_zero, rl] at steps
  unfold carryRound carryPass
  rw [steps]
  generalize hp : propagate 0 (l :: rest) = pr
  obtain ⟨P, high⟩ := pr
  have plen : P.length = 16 := by
    have := propagate_length 0 (l :: rest); rw [hp] at this; simp [rl] at this; omega
  have phigh : high ≤ carryBound := by
    have := propagate_high_le (l :: rest) 0 (Nat.zero_le _) h; rw [hp] at this; exact this
  have plast : P.getD 15 0 < radix := by
    have := propagate_digit_lt 0 (l :: rest) 15; rw [hp] at this; exact this
  have pfirst : P.getD 0 0 < radix := by
    have := propagate_digit_lt 0 (l :: rest) 0; rw [hp] at this; exact this
  have cb : radix * carryBound + radix < 2 ^ 48 := by decide
  have top : P.getD 15 0 + radix * high < 2 ^ 48 := by
    have := Nat.mul_le_mul_left radix phigh; omega
  simp only
  rw [getD_set_self _ _ (by omega)]
  rw [acc_mask top, limb_mask, shr16, List.set_set]
  have m1 : (P.getD 15 0 + radix * high) % radix = P.getD 15 0 := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt plast]
  have d1 : (P.getD 15 0 + radix * high) / radix = high := by
    rw [Nat.add_mul_div_left _ _ (by decide : 0 < radix), Nat.div_eq_of_lt plast, Nat.zero_add]
  rw [m1, d1]
  have self : P.set 15 (P.getD 15 0) = P := by
    rw [getD_lt 0 (by omega : 15 < P.length), List.set_getElem_self]
  rw [self]
  obtain ⟨p0, ps, rfl⟩ : ∃ p0 ps, P = p0 :: ps := by
    cases P with
    | nil => simp at plen
    | cons p0 ps => exact ⟨p0, ps, rfl⟩
  simp only [List.getD_cons_zero] at pfirst
  simp only [Nat.sub_self, List.getD_cons_zero]
  have p0small : p0 < 2 ^ 48 := Nat.lt_of_lt_of_le pfirst (by decide)
  rw [acc_mask (x := p0) p0small]
  simp [List.set_cons_zero, addLow, foldFactor, topDifference, Nat.mul_comm]

/-! ### `carry_limbs` is three `carryPass`es -/

theorem foldl_append_map (f : Nat → Nat) (xs acc : List Nat) :
    xs.foldl (fun r w => r ++ [f w]) acc = acc ++ xs.map f := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih => simp [ih]

theorem carryLimbs_eq (raw : List Nat) (len : raw.length = limbCount)
    (h : ∀ x ∈ raw, x ≤ productLimbBound) :
    carryLimbs raw = carryPass (carryPass (carryPass raw)) := by
  have b1 := (pass_bounded raw h).2
  have b2 := (pass_bounded _ b1).2
  have l1 : (carryPass raw).length = limbCount := by rw [carryPass_length]; exact len
  have l2 : (carryPass (carryPass raw)).length = limbCount := by rw [carryPass_length]; exact l1
  obtain ⟨_, fits, _⟩ := threeCarryPasses raw len h
  unfold carryLimbs
  simp only [List.range', List.foldl_cons, List.foldl_nil]
  rw [carryRound_eq raw len h, carryRound_eq _ l1 b1, carryRound_eq _ l2 b2, foldl_append_map, List.nil_append]
  conv => rhs; rw [← List.map_id (carryPass (carryPass (carryPass raw)))]
  apply List.map_congr_left
  intro x hx
  rw [limb_mask, Nat.mod_eq_of_lt (fits x hx)]; rfl

/-! ### The value of a field element -/

/-- Limb `i` (zero-based) as `limb_at` reads it. -/
def vec (v : List Nat) (i : Fin limbCount) : Nat := limbAt v (i.val + 1)

/-- The value a list of limbs stands for: `Σ limb_at(v, i+1) · 2^(16 i)`. -/
def fv (v : List Nat) : Nat := vectorValue (vec v)

/-- Sixteen limbs below `2^16`: what `carry_limbs` returns. -/
def Tight (v : List Nat) : Prop := v.length = limbCount ∧ ∀ x ∈ v, x < radix

theorem limbAt_lt (v : List Nat) (i : Nat) : limbAt v i < radix := by
  unfold limbAt
  split
  · rw [limb_mask]; exact Nat.mod_lt _ (by decide)
  · decide

theorem vec_lt (v : List Nat) (i : Fin limbCount) : vec v i < radix := limbAt_lt v _

theorem limbAt_tight {v : List Nat} (h : Tight v) (i : Fin limbCount) : vec v i = v.getD i.val 0 := by
  have hi : i.val < v.length := by rw [h.1]; exact i.isLt
  unfold vec limbAt
  rw [Nat.add_sub_cancel, List.getElem?_eq_getElem hi, getD_lt 0 hi]
  simp only
  rw [limb_mask, Nat.mod_eq_of_lt (h.2 _ (List.getElem_mem hi))]

theorem list_finRange {v : List Nat} (hl : v.length = limbCount) :
    v = (List.finRange limbCount).map (fun i => v.getD i.val 0) := by
  apply List.ext_getElem (by simp [hl])
  intro n h1 h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]

theorem fv_tight {v : List Nat} (h : Tight v) : fv v = value v := by
  conv => rhs; rw [list_finRange h.1]
  rw [value_finRange]
  unfold fv vectorValue
  congr 1
  apply List.map_congr_left
  intro i _
  rw [limbAt_tight h]

theorem fv_lt (v : List Nat) : fv v < capacity := by
  have h := fitted_value_lt ((List.finRange limbCount).map (vec v)) (by
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact vec_lt v i)
  rw [value_finRange] at h
  simpa [fv, vectorValue, capacity] using h

theorem carry_tight (raw : List Nat) (len : raw.length = limbCount)
    (bound : ∀ x ∈ raw, x ≤ productLimbBound) :
    Tight (carryLimbs raw) ∧ fv (carryLimbs raw) % prime = value raw % prime := by
  obtain ⟨l, fits, md⟩ := threeCarryPasses raw len bound
  rw [carryLimbs_eq raw len bound]
  have t : Tight (carryPass (carryPass (carryPass raw))) := ⟨l, fits⟩
  exact ⟨t, by rw [fv_tight t, md]⟩

theorem foldValue_small {n : Nat} (h : n < capacity) : foldValue n = n := by
  unfold foldValue
  rw [Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h]; simp

theorem carry_exact (raw : List Nat) (len : raw.length = limbCount)
    (bound : ∀ x ∈ raw, x ≤ productLimbBound) (small : value raw < capacity) :
    fv (carryLimbs raw) = value raw := by
  have l1 : (carryPass raw).length = limbCount := by rw [carryPass_length]; exact len
  have l2 : (carryPass (carryPass raw)).length = limbCount := by rw [carryPass_length]; exact l1
  obtain ⟨l, fits, _⟩ := threeCarryPasses raw len bound
  rw [carryLimbs_eq raw len bound, fv_tight ⟨l, fits⟩, carryPass_value _ l2, carryPass_value _ l1,
    carryPass_value _ len, foldValue_small small, foldValue_small small, foldValue_small small]

theorem mem_finRange_map {f : Fin limbCount → Nat} {x : Nat} (h : x ∈ (List.finRange limbCount).map f) :
    ∃ i, x = f i := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
  exact ⟨i, rfl⟩

/-! ### Addition and subtraction -/

/-- A `while count(acc) < n` loop that appends `f(count(acc) + 1)`. -/
theorem loopAppend (n : Nat) (f : Nat → Nat) : ∀ (fuel : Nat) (acc : List Nat), n - acc.length ≤ fuel →
    loopWhile (fun s => decide (s.length < n)) (fun s => s ++ [f (s.length + 1)]) fuel acc =
      acc ++ (List.range' (acc.length + 1) (n - acc.length)).map f := by
  intro fuel
  induction fuel with
  | zero =>
    intro acc h
    rw [Nat.le_zero.mp h]; simp [loopWhile]
  | succ fuel ih =>
    intro acc h
    unfold loopWhile
    by_cases lt : acc.length < n
    · rw [if_pos (by simpa using lt), ih _ (by simp; omega)]
      have e : n - acc.length = (n - (acc ++ [f (acc.length + 1)]).length) + 1 := by simp; omega
      rw [e, List.range'_succ]
      simp [Nat.add_assoc]
    · rw [if_neg (by simpa using lt)]
      have e : n - acc.length = 0 := by omega
      simp [e]

theorem range'_finRange (f : Nat → Nat) :
    (List.range' 1 16).map f = (List.finRange limbCount).map (fun i => f (i.val + 1)) := by
  apply List.ext_getElem (by simp <;> decide)
  intro n h1 h2
  simp [List.getElem_range', Nat.add_comm]

theorem addRaw (a b : List Nat) :
    loopWhile (fun sum => decide (sum.length < 16)) (addStep a b) 16 [] =
      (List.finRange limbCount).map (fun i => vec a i + vec b i) := by
  have e : addStep a b = fun s => s ++ [(fun index => limbAt a index + limbAt b index) (s.length + 1)] := rfl
  rw [e]
  refine (loopAppend 16 (fun index => limbAt a index + limbAt b index) 16 [] (by simp)).trans ?_
  simp only [List.length_nil, List.nil_append]
  exact range'_finRange _

theorem fieldAdd_tight (a b : List Nat) :
    Tight (fieldAdd a b) ∧ fv (fieldAdd a b) % prime = (fv a + fv b) % prime := by
  unfold fieldAdd
  rw [addRaw]
  have r := carry_tight ((List.finRange limbCount).map (fun i => vec a i + vec b i)) (by simp) (by
    intro x hx
    obtain ⟨i, rfl⟩ := mem_finRange_map hx
    exact (elementaryLimbBounds _ _ 0 (vec_lt a i) (vec_lt b i) (by decide)).1)
  refine ⟨r.1, ?_⟩
  rw [r.2, value_finRange]
  exact congrArg (· % prime) (vectorValue_add (vec a) (vec b))

theorem fv_fieldAdd (a b : List Nat) : fv (fieldAdd a b) % prime = (fv a + fv b) % prime :=
  (fieldAdd_tight a b).2

/-- When the sum is below `2^256` the carried sum is exact. -/
theorem fv_fieldAdd_exact (a b : List Nat) (h : fv a + fv b < capacity) : fv (fieldAdd a b) = fv a + fv b := by
  unfold fieldAdd
  rw [addRaw]
  have e : value ((List.finRange limbCount).map (fun i => vec a i + vec b i)) = fv a + fv b := by
    rw [value_finRange]; exact vectorValue_add (vec a) (vec b)
  rw [carry_exact _ (by simp) (by
    intro x hx
    obtain ⟨i, rfl⟩ := mem_finRange_map hx
    exact (elementaryLimbBounds _ _ 0 (vec_lt a i) (vec_lt b i) (by decide)).1) (by rw [e]; exact h), e]

theorem subRaw (a b : List Nat) :
    loopWhile (fun difference => decide (difference.length < 16)) (subStep a b) 16
      ([] ++ [limbAt a 1 + 2 * (65536 - 38) - limbAt b 1]) =
      (List.finRange limbCount).map (subtractDigit (vec a) (vec b)) := by
  have e : subStep a b = fun s => s ++
      [(fun index => limbAt a index + 2 * 65535 - limbAt b index) (s.length + 1)] := rfl
  rw [e]
  refine (loopAppend 16 (fun index => limbAt a index + 2 * 65535 - limbAt b index) 16 _ (by simp)).trans ?_
  apply List.ext_getElem (by simp <;> decide)
  intro n h1 h2
  rcases n with _ | n
  · simp [subtractDigit, subtractPad, vec, radix, foldFactor, topDifference]
  · simp only [List.nil_append, List.length_cons, List.length_nil, Nat.zero_add, List.singleton_append] at h1 ⊢
    rw [List.getElem_cons_succ, List.getElem_map, List.getElem_range', List.getElem_map]
    simp [subtractDigit, subtractPad, vec, radix, List.getElem_finRange]
    rw [show 2 + n = n + 1 + 1 by omega]

theorem fieldSubtract_tight (a b : List Nat) :
    Tight (fieldSubtract a b) ∧ (fv (fieldSubtract a b) + fv b) % prime = fv a % prime := by
  unfold fieldSubtract
  simp only
  rw [subRaw]
  have r := carry_tight ((List.finRange limbCount).map (subtractDigit (vec a) (vec b))) (by simp) (by
    intro x hx
    obtain ⟨i, rfl⟩ := mem_finRange_map hx
    exact (subtractDigit_fits (vec a) (vec b) i (vec_lt a i) (vec_lt b i)).2)
  refine ⟨r.1, ?_⟩
  rw [Nat.add_mod, r.2, value_finRange, ← Nat.add_mod]
  show (vectorValue (subtractDigit (vec a) (vec b)) + vectorValue (vec b)) % prime = vectorValue (vec a) % prime
  rw [subtractDigits_value _ _ (vec_lt a) (vec_lt b), Nat.add_mul_mod_self_right]

theorem fv_fieldSubtract (a b : List Nat) : (fv (fieldSubtract a b) + fv b) % prime = fv a % prime :=
  (fieldSubtract_tight a b).2

/-! ### Multiplication -/

/-- One accumulation `product[k+1] = bit_and(product[k+1], ACCUMULATOR_MASK) + t`. -/
def cellOp (product : List Nat) (op : Nat × Nat) : List Nat :=
  product.set op.1 ((product.getD op.1 0 &&& 281474976710655) + op.2)

/-- The terms a list of accumulations adds to cell `k`. -/
def opSum (ops : List (Nat × Nat)) (k : Nat) : Nat := ((ops.filter (fun op => op.1 == k)).map Prod.snd).sum

theorem getD_set (l : List Nat) (i k a : Nat) (h : i < l.length) :
    (l.set i a).getD k 0 = if i = k then a else l.getD k 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases e : i = k
  · subst e; simp [h]
  · simp [e, List.getD_eq_getElem?_getD]

/-- While every cell stays below `2^48` the masks are inert and each cell
receives exactly the sum of its terms. -/
theorem cellOps_eq (ops : List (Nat × Nat)) : ∀ (init : List Nat), init.length = 16 →
    (∀ op ∈ ops, op.1 < 16) → (∀ k < 16, init.getD k 0 + opSum ops k < 2 ^ 48) →
    (ops.foldl cellOp init).length = 16 ∧
      ∀ k < 16, (ops.foldl cellOp init).getD k 0 = init.getD k 0 + opSum ops k := by
  induction ops with
  | nil => intro init hl _ _; simp [opSum, hl]
  | cons op ops ih =>
    intro init hl hk hb
    obtain ⟨k0, t0⟩ := op
    have hk0 : k0 < 16 := hk (k0, t0) (by simp)
    have sumcons : ∀ k, opSum ((k0, t0) :: ops) k = (if k0 = k then t0 else 0) + opSum ops k := by
      intro k; by_cases e : k0 = k <;> simp [opSum, e]
    have small : init.getD k0 0 < 2 ^ 48 := by have := hb k0 hk0; omega
    have step : cellOp init (k0, t0) = init.set k0 (init.getD k0 0 + t0) := by
      simp only [cellOp]; rw [acc_mask small]
    rw [List.foldl_cons, step]
    obtain ⟨l1, h1⟩ := ih (init.set k0 (init.getD k0 0 + t0)) (by simp [hl])
      (fun op hop => hk op (List.mem_cons_of_mem _ hop)) (by
        intro k hk'
        have := hb k hk'
        rw [sumcons] at this
        rw [getD_set _ _ _ _ (by omega)]
        by_cases e : k0 = k
        · subst e; rw [if_pos rfl] at this ⊢; omega
        · rw [if_neg e] at this ⊢; omega)
    refine ⟨l1, fun k hk' => ?_⟩
    rw [h1 k hk', getD_set _ _ _ _ (by omega), sumcons]
    by_cases e : k0 = k
    · subst e; simp; omega
    · simp [e]

/-- The accumulation step `(i, j)` of `field_multiply` (1-based limbs). -/
def mulOp (a b : List Nat) (i j : Nat) : Nat × Nat :=
  let index := i + j - 1
  ((if index > 16 then index - 16 else index) - 1,
    if index > 16 then limbAt a i * limbAt b j * 38 else limbAt a i * limbAt b j)

def pairs : List (Fin limbCount × Fin limbCount) :=
  (List.finRange limbCount).flatMap fun i => (List.finRange limbCount).map fun j => (i, j)

theorem range'_eq_finRange : List.range' 1 16 = (List.finRange limbCount).map (fun i => i.val + 1) := by
  decide

theorem mulLoops (a b init : List Nat) :
    (List.range' 1 16).foldl (mulRow a b) init =
      (pairs.map (fun p => mulOp a b (p.1.val + 1) (p.2.val + 1))).foldl cellOp init := by
  have row : ∀ product i, mulRow a b product i = ((List.range' 1 16).map (mulOp a b i)).foldl cellOp product := by
    intro product i
    rw [List.foldl_map]; rfl
  have e : pairs.map (fun p => mulOp a b (p.1.val + 1) (p.2.val + 1)) =
      (List.range' 1 16).flatMap (fun i => (List.range' 1 16).map (mulOp a b i)) := by
    simp only [pairs, range'_eq_finRange, List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def]
  rw [e, List.foldl_flatMap]
  exact congrArg (fun f => List.foldl f init (List.range' 1 16)) (funext fun p => funext fun i => row p i)

theorem opSum_mul (a b : List Nat) (k : Fin limbCount) :
    opSum (pairs.map (fun p => mulOp a b (p.1.val + 1) (p.2.val + 1))) k.val =
      productCoefficient (vec a) (vec b) k := by
  unfold opSum productCoefficient coefficientTerms
  rw [List.filter_map, List.map_map]
  change _ = ((pairs.filter _).map _).sum
  congr 1
  rw [List.filter_congr (q := fun p => (p.1.val + p.2.val) % limbCount == k.val)]
  · apply List.map_congr_left
    intro p _
    obtain ⟨i, j⟩ := p
    have hi : i.val < 16 := i.isLt
    have hj : j.val < 16 := j.isLt
    simp only [Function.comp_def, mulOp, weightedProduct, vec]
    by_cases w : limbCount ≤ i.val + j.val
    · have w' : i.val + 1 + (j.val + 1) - 1 > 16 := by unfold limbCount at w; omega
      rw [if_pos w', if_pos w]; rfl
    · have w' : ¬ i.val + 1 + (j.val + 1) - 1 > 16 := by unfold limbCount at w; omega
      rw [if_neg w', if_neg w, Nat.mul_one]
  · intro p _
    obtain ⟨i, j⟩ := p
    have hi : i.val < 16 := i.isLt
    have hj : j.val < 16 := j.isLt
    simp only [Function.comp_def, mulOp]
    show (_ == k.val) = ((i.val + j.val) % 16 == k.val)
    by_cases w : 16 ≤ i.val + j.val
    · rw [if_pos (by omega), Nat.mod_eq_sub_mod w, Nat.mod_eq_of_lt (by omega)]
      congr 1; omega
    · rw [if_neg (by omega), Nat.mod_eq_of_lt (by omega)]
      congr 1; omega

theorem mulRaw (a b : List Nat) :
    (List.range' 1 16).foldl (mulRow a b) [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] =
      (List.finRange limbCount).map (productCoefficient (vec a) (vec b)) := by
  rw [mulLoops]
  have bound : ∀ k (hk : k < 16), opSum (pairs.map (fun p => mulOp a b (p.1.val + 1) (p.2.val + 1))) k ≤
      productLimbBound := by
    intro k hk
    rw [opSum_mul a b ⟨k, hk⟩]
    exact coefficient_bounded _ _ (vec_lt a) (vec_lt b) ⟨k, hk⟩
  obtain ⟨len, cells⟩ := cellOps_eq (pairs.map (fun p => mulOp a b (p.1.val + 1) (p.2.val + 1)))
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl (by
      intro op hop
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hop
      have hi : p.1.val < 16 := p.1.isLt
      have hj : p.2.val < 16 := p.2.isLt
      simp only [mulOp]
      split <;> omega) (by
      intro k hk
      have := bound k hk
      have b48 : productLimbBound < 2 ^ 48 := by decide
      have z : ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Nat).getD k 0 = 0 := by
        rw [List.getD_eq_getElem?_getD]
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨
          k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15) with
          h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> rfl
      omega)
  apply List.ext_getElem (by rw [len]; simp <;> decide)
  intro k h1 h2
  have hk : k < 16 := by rw [len] at h1; exact h1
  have c := cells k hk
  rw [getD_lt 0 h1] at c
  rw [c, List.getElem_map, List.getElem_finRange]
  have z : ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Nat).getD k 0 = 0 := by
    rw [List.getD_eq_getElem?_getD]
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨
      k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15) with
      h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> rfl
  rw [z, Nat.zero_add, opSum_mul a b ⟨k, hk⟩]
  rfl

theorem fieldMultiply_tight (a b : List Nat) :
    Tight (fieldMultiply a b) ∧ fv (fieldMultiply a b) % prime = fv a * fv b % prime := by
  unfold fieldMultiply
  rw [mulRaw]
  have r := carry_tight ((List.finRange limbCount).map (productCoefficient (vec a) (vec b))) (by simp) (by
    intro x hx
    obtain ⟨i, rfl⟩ := mem_finRange_map hx
    exact coefficient_bounded _ _ (vec_lt a) (vec_lt b) i)
  refine ⟨r.1, ?_⟩
  rw [r.2, value_finRange]
  exact productValue_mod (vec a) (vec b)

theorem fv_fieldMultiply (a b : List Nat) : fv (fieldMultiply a b) % prime = fv a * fv b % prime :=
  (fieldMultiply_tight a b).2

/-! ### The field `GF(p)` -/

instance : NeZero prime := ⟨by decide⟩

/-- The integers modulo `p = 2^255 - 19`. -/
abbrev F := Fin prime

/-- The field element a list of limbs stands for. -/
def toF (v : List Nat) : F := ⟨fv v % prime, Nat.mod_lt _ (by decide)⟩

theorem toF_val (v : List Nat) : (toF v).val = fv v % prime := rfl

theorem toF_add (a b : List Nat) : toF (fieldAdd a b) = toF a + toF b := by
  apply Fin.ext
  rw [Fin.val_add, toF_val, toF_val, toF_val, fv_fieldAdd, Nat.add_mod]

theorem toF_mul (a b : List Nat) : toF (fieldMultiply a b) = toF a * toF b := by
  apply Fin.ext
  rw [Fin.val_mul, toF_val, toF_val, toF_val, fv_fieldMultiply, Nat.mul_mod]

theorem toF_square (a : List Nat) : toF (fieldSquare a) = toF a * toF a := toF_mul a a

theorem toF_sub (a b : List Nat) : toF (fieldSubtract a b) = toF a - toF b := by
  apply Fin.ext
  rw [Fin.val_sub, toF_val, toF_val, toF_val]
  have h := fv_fieldSubtract a b
  have pp : 0 < prime := by decide
  have h1 := Nat.mod_lt (fv b) pp
  have h2 := Nat.mod_lt (fv (fieldSubtract a b)) pp
  rw [Nat.add_mod] at h
  generalize fv (fieldSubtract a b) % prime = s at *
  generalize fv b % prime = x at *
  generalize fv a % prime = y at *
  by_cases c : s + x < prime
  · rw [Nat.mod_eq_of_lt c] at h
    subst h
    rw [show prime - x + (s + x) = s + prime by omega, Nat.add_mod_right, Nat.mod_eq_of_lt h2]
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
    subst h
    rw [show prime - x + (s + x - prime) = s by omega, Nat.mod_eq_of_lt h2]

theorem fieldConstant_tight {c : Nat} (h : c < radix) : Tight (fieldConstant c) := by
  refine ⟨rfl, ?_⟩
  intro x hx
  simp [fieldConstant] at hx
  rcases hx with rfl | rfl
  · exact h
  · decide

theorem fv_fieldConstant {c : Nat} (h : c < radix) : fv (fieldConstant c) = c := by
  rw [fv_tight (fieldConstant_tight h)]; simp [fieldConstant, value]

theorem toF_fieldConstant {c : Nat} (h : c < radix) : toF (fieldConstant c) = ⟨c % prime, Nat.mod_lt _ (by decide)⟩ := by
  apply Fin.ext; rw [toF_val, fv_fieldConstant h]

theorem toF_one : toF (fieldConstant 1) = 1 := by
  apply Fin.ext; rw [toF_val, fv_fieldConstant (by decide)]; rfl

/-- The bit of `p - 2` that `field_inverse` tests at a step. -/
def inverseBit (step : Nat) : Bool := decide (8 ≤ 255 - 1 - step) || Nat.testBit 0xEB (255 - 1 - step)

/-- The condition of `field_inverse` is that bit. -/
theorem inverse_condition : ∀ step < 255,
    decide ((255 - 1 - step ≥ 8) ∨ ((235 >>> (255 - 1 - step)) &&& 1 = 1)) = inverseBit step := by
  decide +kernel

theorem inverseBits_eq : Field25519Power.inverseBits = (List.range' 0 255).map inverseBit := by
  unfold Field25519Power.inverseBits
  rw [List.range_eq_range']
  apply List.map_congr_left
  intro s _
  rfl

theorem toF_invStep (v r : List Nat) (s : Nat) (hs : s < 255) :
    toF (invStep v r s) = if inverseBit s then toF r * toF r * toF v else toF r * toF r := by
  have hc := inverse_condition s hs
  unfold invStep
  simp only
  by_cases c : (255 - 1 - s ≥ 8) ∨ ((235 >>> (255 - 1 - s)) &&& 1 = 1)
  · rw [if_pos c, toF_mul, toF_square, ← hc, if_pos (decide_eq_true c)]
  · rw [if_neg c, toF_square, ← hc, if_neg (by rw [decide_eq_true_eq]; exact c)]

theorem toF_fieldInverse (v : List Nat) : toF (fieldInverse v) = toF v ^ (prime - 2) := by
  rw [← Field25519Power.inversePower, Field25519Power.powerAfter, inverseBits_eq, List.foldl_map, ← toF_one]
  unfold fieldInverse
  have key : ∀ (steps : List Nat) (r : List Nat), (∀ s ∈ steps, s < 255) →
      toF (steps.foldl (invStep v) r) = steps.foldl (fun result step =>
        if inverseBit step then result * result * toF v else result * result) (toF r) := by
    intro steps
    induction steps with
    | nil => intro r _; rfl
    | cons s ss ih =>
      intro r hs
      rw [List.foldl_cons, List.foldl_cons, ih _ (fun x hx => hs x (List.mem_cons_of_mem _ hx)),
        toF_invStep v r s (hs s (by simp))]
  exact key _ _ (fun s hs => by simp at hs; omega)

/-! ### The value through `limb_at` -/

/-- The sixteen limbs as `limb_at` reads them. -/
def limbList (v : List Nat) : List Nat := (List.range' 1 16).map (limbAt v)

theorem fv_eq_value (v : List Nat) : fv v = value (limbList v) := by
  unfold limbList
  rw [range'_finRange, value_finRange]; rfl

theorem limbs_tight (v : List Nat) : Tight (limbList v) := by
  refine ⟨by simp [limbList, limbCount], ?_⟩
  intro x hx
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
  exact limbAt_lt v i

theorem limbAt_limbs (v : List Nat) {i : Nat} (h1 : 1 ≤ i) (h2 : i ≤ 16) : limbAt (limbList v) i = limbAt v i := by
  have hi : i - 1 < (limbList v).length := by simp [limbList]; omega
  have e : (limbList v)[i - 1]? = some (limbAt v i) := by
    rw [List.getElem?_eq_getElem hi]
    simp only [limbList, List.getElem_map, List.getElem_range', Nat.one_mul]
    rw [show 1 + (i - 1) = i by omega]
  show (match (limbList v)[i - 1]? with | some word => word &&& 65535 | none => 0) = limbAt v i
  rw [e]
  simp only
  rw [limb_mask, Nat.mod_eq_of_lt (limbAt_lt v i)]

theorem fv_limbs (v : List Nat) : fv (limbList v) = fv v := by
  rw [fv_eq_value, fv_eq_value]
  congr 1
  apply List.map_congr_left
  intro i hi
  simp at hi
  exact limbAt_limbs v (by omega) (by omega)

theorem top_mask (x : Nat) : x &&& 32767 = x % 32768 := by
  have e : (32767 : Nat) = 2 ^ 15 - 1 := by decide
  rw [e, WordLemmas.mask_eq_mod]

theorem shr15 (x : Nat) : x >>> 15 = x / 32768 := WordLemmas.shr_eq_div x 15

/-! ### `swap_fields` -/

theorem swap_foldl (l r : List Nat) (mask : Nat) (xs acc1 acc2 : List Nat) :
    xs.foldl (swapStep l r mask) (acc1, acc2) =
      (acc1 ++ xs.map (fun i => limbAt l i ^^^ ((limbAt l i ^^^ limbAt r i) &&& mask)),
       acc2 ++ xs.map (fun i => limbAt r i ^^^ ((limbAt l i ^^^ limbAt r i) &&& mask))) := by
  induction xs generalizing acc1 acc2 with
  | nil => simp
  | cons x xs ih => simp [swapStep, ih]

theorem xor_swap {x y : Nat} (hx : x < radix) (hy : y < radix) : x ^^^ ((x ^^^ y) &&& 65535) = y := by
  have hxy : x ^^^ y < 2 ^ 16 := Nat.xor_lt_two_pow hx hy
  rw [limb_mask, Nat.mod_eq_of_lt (show x ^^^ y < radix from hxy), ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

/-- `swap_fields` with flag 1 exchanges the two values, with flag 0 keeps
them (as the limbList `limb_at` reads). -/
theorem swapFields_eq (l r : List Nat) (flag : Nat) (hf : flag ≤ 1) :
    swapFields l r flag = if flag = 1 then (limbList r, limbList l) else (limbList l, limbList r) := by
  unfold swapFields
  rw [swap_foldl]
  rcases (by omega : flag = 0 ∨ flag = 1) with rfl | rfl
  · simp only [Nat.mul_zero, Nat.zero_and, Nat.and_zero, Nat.xor_zero, List.nil_append]
    rfl
  · simp only [Nat.mul_one, Nat.and_self, List.nil_append, if_true, limbList]
    congr 1 <;> apply List.map_congr_left <;> intro i _
    · exact xor_swap (limbAt_lt _ _) (limbAt_lt _ _)
    · rw [Nat.xor_comm (limbAt l i)]; exact xor_swap (limbAt_lt _ _) (limbAt_lt _ _)

/-! ### `fold_top` -/

theorem foldRaw (v : List Nat) :
    loopWhile (fun folded => decide (folded.length < 16)) (foldStep v) 16 [] =
      (List.range' 1 16).map (fun index => if index = 1 then limbAt v 1 + 19 * (limbAt v 16 >>> 15)
        else if index = 16 then limbAt v 16 &&& 32767 else limbAt v index) := by
  have e : foldStep v = fun s => s ++ [(fun index => if index = 1 then limbAt v 1 + 19 * (limbAt v 16 >>> 15)
        else if index = 16 then limbAt v 16 &&& 32767 else limbAt v index) (s.length + 1)] := by
    funext s
    unfold foldStep
    simp only
    split
    · rename_i h; rw [h]
    · split
      · rename_i h1 h2; rw [h2]
      · rfl
  rw [e]
  refine (loopAppend 16 (fun index => if index = 1 then limbAt v 1 + 19 * (limbAt v 16 >>> 15)
        else if index = 16 then limbAt v 16 &&& 32767 else limbAt v index) 16 [] (by simp)).trans ?_
  simp

theorem foldRaw_value (v : List Nat) :
    value ((List.range' 1 16).map (fun index => if index = 1 then limbAt v 1 + 19 * (limbAt v 16 >>> 15)
        else if index = 16 then limbAt v 16 &&& 32767 else limbAt v index)) = foldTopValue (fv v) := by
  rw [fv_eq_value]
  have b1 := limbAt_lt v 1
  have b2 := limbAt_lt v 2
  have b3 := limbAt_lt v 3
  have b4 := limbAt_lt v 4
  have b5 := limbAt_lt v 5
  have b6 := limbAt_lt v 6
  have b7 := limbAt_lt v 7
  have b8 := limbAt_lt v 8
  have b9 := limbAt_lt v 9
  have b10 := limbAt_lt v 10
  have b11 := limbAt_lt v 11
  have b12 := limbAt_lt v 12
  have b13 := limbAt_lt v 13
  have b14 := limbAt_lt v 14
  have b15 := limbAt_lt v 15
  have b16 := limbAt_lt v 16
  simp only [limbList, List.range', List.map, value, top_mask, shr15, foldTopValue, topRadix, topDifference,
    radix, fieldBits, Nat.reducePow, Nat.reduceEqDiff, ↓reduceIte, Nat.reduceAdd] at *
  omega

theorem fv_foldTop (v : List Nat) : Tight (foldTop v) ∧ fv (foldTop v) = foldTopValue (fv v) := by
  unfold foldTop
  rw [foldRaw]
  have bound : ∀ x ∈ (List.range' 1 16).map (fun index => if index = 1 then limbAt v 1 + 19 * (limbAt v 16 >>> 15)
        else if index = 16 then limbAt v 16 &&& 32767 else limbAt v index), x ≤ productLimbBound := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    have h1 := limbAt_lt v 1
    have h16 := limbAt_lt v 16
    have hi := limbAt_lt v i
    have pb : radix + 19 * 2 ≤ productLimbBound := by decide
    have t16 : limbAt v 16 >>> 15 ≤ 1 := by rw [shr15]; simp only [radix] at h16; omega
    have m16 : limbAt v 16 &&& 32767 ≤ limbAt v 16 := Nat.and_le_left
    split
    · omega
    · split <;> omega
  have len : ((List.range' 1 16).map (fun index => if index = 1 then limbAt v 1 + 19 * (limbAt v 16 >>> 15)
        else if index = 16 then limbAt v 16 &&& 32767 else limbAt v index)).length = limbCount := by simp [limbCount]
  refine ⟨(carry_tight _ len bound).1, ?_⟩
  rw [carry_exact _ len bound, foldRaw_value]
  rw [foldRaw_value]
  have := first_top_fold _ (fv_lt v)
  have c : topRadix + topDifference < capacity := by decide
  omega

/-! ### `encode_field` -/

/-- The `n` little-endian octets of `x` (modulo `2^(8n)`). -/
def octets : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, x => x % 256 :: octets n (x / 256)

theorem octets_value (ms : List Nat) (h : ∀ m ∈ ms, m < radix) :
    octets (2 * ms.length) (value ms) = ms.flatMap (fun m => [m % 256, m / 256]) := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    have hm := h m (by simp)
    simp only [List.length_cons, Nat.mul_succ, value, List.flatMap_cons]
    rw [show 2 * ms.length + 2 = (2 * ms.length + 1) + 1 by omega, octets, octets,
      ← ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    simp only [radix] at hm ⊢
    have e1 : (m + 65536 * value ms) % 256 = m % 256 := by omega
    have e2 : (m + 65536 * value ms) / 256 % 256 = m / 256 := by omega
    have e3 : (m + 65536 * value ms) / 256 / 256 = value ms := by omega
    rw [e1, e2, e3]; rfl

theorem encode_foldl (chosen : List Nat) (xs acc : List Nat) :
    xs.foldl (encodeStep chosen) acc = acc ++ xs.flatMap (fun i =>
      [(if i = 16 then limbAt chosen i &&& 32767 else limbAt chosen i) &&& 255,
       (if i = 16 then limbAt chosen i &&& 32767 else limbAt chosen i) >>> 8]) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih => simp [encodeStep, ih]

/-- The output loop of `encode_field` on limbList read through `limb_at`: the
32 octets of the value with bit 255 cleared. -/
theorem encodeLoop (w : List Nat) :
    (List.range' 1 16).foldl (encodeStep (limbList w)) [] = octets 32 (fv w % 2 ^ 255) := by
  rw [encode_foldl, List.nil_append]
  obtain ⟨ms, hmsd⟩ : ∃ ms, ms = (List.range' 1 16).map (fun i => if i = 16 then limbAt w i % 32768 else limbAt w i) :=
    ⟨_, rfl⟩
  have hms : ∀ m ∈ ms, m < radix := by
    intro m hm
    rw [hmsd] at hm
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm
    have := limbAt_lt w i
    split
    · simp only [radix] at this ⊢; omega
    · exact this
  have val : value ms = fv w % 2 ^ 255 := by
    rw [fv_eq_value]
    have b1 := limbAt_lt w 1
    have b2 := limbAt_lt w 2
    have b3 := limbAt_lt w 3
    have b4 := limbAt_lt w 4
    have b5 := limbAt_lt w 5
    have b6 := limbAt_lt w 6
    have b7 := limbAt_lt w 7
    have b8 := limbAt_lt w 8
    have b9 := limbAt_lt w 9
    have b10 := limbAt_lt w 10
    have b11 := limbAt_lt w 11
    have b12 := limbAt_lt w 12
    have b13 := limbAt_lt w 13
    have b14 := limbAt_lt w 14
    have b15 := limbAt_lt w 15
    have b16 := limbAt_lt w 16
    simp only [hmsd, limbList, List.range', List.map, value, radix, Nat.reducePow, Nat.reduceEqDiff, ↓reduceIte,
      Nat.reduceAdd] at *
    omega
  have lhs : (List.range' 1 16).flatMap (fun i =>
      [(if i = 16 then limbAt (limbList w) i &&& 32767 else limbAt (limbList w) i) &&& 255,
       (if i = 16 then limbAt (limbList w) i &&& 32767 else limbAt (limbList w) i) >>> 8]) =
      ms.flatMap (fun m => [m % 256, m / 256]) := by
    rw [hmsd, List.flatMap_def, List.flatMap_def, List.map_map]
    congr 1
    apply List.map_congr_left
    intro i hi
    simp at hi
    rw [limbAt_limbs w (by omega) (by omega)]
    have e : (255 : Nat) = 2 ^ 8 - 1 := by decide
    simp only [Function.comp_def]
    rw [e, WordLemmas.mask_eq_mod, WordLemmas.shr_eq_div, top_mask]
  have len : ms.length = 16 := by rw [hmsd]; simp
  rw [lhs, ← val, ← octets_value ms hms, len]

theorem fv_fold_fold (v : List Nat) :
    fv (foldTop (foldTop v)) = foldTopValue (foldTopValue (fv v)) ∧
      foldTopValue (foldTopValue (fv v)) < topRadix := by
  rw [(fv_foldTop _).2, (fv_foldTop _).2]
  exact ⟨rfl, second_top_fold _ (first_top_fold _ (fv_lt v))⟩

/-- `encode_field` returns the 32 little-endian octets of `fv v mod p`. -/
theorem encodeField_eq (v : List Nat) : encodeField v = octets 32 (fv v % prime) := by
  unfold encodeField
  simp only
  obtain ⟨ff, fflt⟩ := fv_fold_fold v
  generalize hf : foldTop (foldTop v) = folded at ff
  generalize hf2 : foldTopValue (foldTopValue (fv v)) = f2 at ff fflt
  have c19 : fv (fieldConstant 19) = 19 := fv_fieldConstant (by decide)
  have cap : topRadix + topDifference < capacity := by decide
  have red : fv (fieldAdd folded (fieldConstant 19)) = f2 + 19 := by
    rw [fv_fieldAdd_exact _ _ (by rw [ff, c19]; unfold topDifference at cap; omega), ff, c19]
  generalize hr : fieldAdd folded (fieldConstant 19) = reduced at red
  have above : limbAt reduced 16 >>> 15 = (f2 + 19) / 2 ^ 255 := by
    rw [← red, fv_eq_value, shr15]
    have b1 := limbAt_lt reduced 1
    have b2 := limbAt_lt reduced 2
    have b3 := limbAt_lt reduced 3
    have b4 := limbAt_lt reduced 4
    have b5 := limbAt_lt reduced 5
    have b6 := limbAt_lt reduced 6
    have b7 := limbAt_lt reduced 7
    have b8 := limbAt_lt reduced 8
    have b9 := limbAt_lt reduced 9
    have b10 := limbAt_lt reduced 10
    have b11 := limbAt_lt reduced 11
    have b12 := limbAt_lt reduced 12
    have b13 := limbAt_lt reduced 13
    have b14 := limbAt_lt reduced 14
    have b15 := limbAt_lt reduced 15
    have b16 := limbAt_lt reduced 16
    simp only [limbList, List.range', List.map, value, radix, Nat.reducePow, Nat.reduceAdd] at *
    omega
  have flag : (f2 + 19) / 2 ^ 255 ≤ 1 := by
    simp only [topRadix, fieldBits] at fflt; omega
  rw [above, swapFields_eq _ _ _ flag]
  have canon : selectCanonical f2 = fv v % prime := by rw [← hf2]; exact canonicalValue _ (fv_lt v)
  rw [← canon]
  simp only [topRadix, fieldBits] at fflt
  by_cases big : 2 ^ 255 ≤ f2 + 19
  · have sel : selectCanonical f2 = (f2 + 19) % 2 ^ 255 := by
      unfold selectCanonical; rw [if_pos (by simpa [topRadix, fieldBits, topDifference] using big)]; rfl
    rw [if_pos (by omega), sel]
    dsimp only
    rw [encodeLoop, red]
  · have sel : selectCanonical f2 = f2 := by
      unfold selectCanonical; rw [if_neg (by simpa [topRadix, fieldBits, topDifference] using big)]
    rw [if_neg (by omega), sel]
    dsimp only
    rw [encodeLoop, ff, Nat.mod_eq_of_lt fflt]

/-! ### Octet strings -/

/-- The little-endian number of a list of octets. -/
def leNum : List Nat → Nat
  | [] => 0
  | b :: bs => b + 256 * leNum bs

theorem octets_length (n x : Nat) : (octets n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [octets, ih]

theorem octets_lt (n x : Nat) : ∀ b ∈ octets n x, b < 256 := by
  induction n generalizing x with
  | zero => simp [octets]
  | succ n ih =>
    intro b hb
    simp only [octets, List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact Nat.mod_lt _ (by decide)
    · exact ih _ b hb

theorem leNum_octets (n x : Nat) : leNum (octets n x) = x % 256 ^ n := by
  induction n generalizing x with
  | zero => simp [octets, leNum, Nat.mod_one]
  | succ n ih =>
    rw [octets, leNum, ih, Nat.pow_succ, Nat.mul_comm (256 ^ n) 256, Nat.mod_mul]

theorem octets_leNum (bytes : List Nat) (h : ∀ b ∈ bytes, b < 256) : octets bytes.length (leNum bytes) = bytes := by
  induction bytes with
  | nil => rfl
  | cons b bs ih =>
    have hb := h b (by simp)
    rw [List.length_cons, octets, leNum, show (b + 256 * leNum bs) / 256 = leNum bs by omega,
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    congr 1
    omega

theorem leNum_lt (bytes : List Nat) (h : ∀ b ∈ bytes, b < 256) : leNum bytes < 256 ^ bytes.length := by
  rw [← octets_leNum bytes h, leNum_octets, octets_length]
  exact Nat.mod_lt _ (Nat.pow_pos (by decide))

/-- Two octet strings of the same length are equal exactly when their
numbers are. -/
theorem octets_eq_iff (n x y : Nat) (hx : x < 256 ^ n) (hy : y < 256 ^ n) : octets n x = octets n y ↔ x = y := by
  constructor
  · intro h
    have := congrArg leNum h
    rwa [leNum_octets, leNum_octets, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
  · intro h; rw [h]

/-! ### `decode_fixed_field` -/

theorem list32 (l : List Nat) (h : l.length = 32) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31, l = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] := by
  rcases l with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ | ⟨b12, _ | ⟨b13, _ | ⟨b14, _ | ⟨b15, _ | ⟨b16, _ | ⟨b17, _ | ⟨b18, _ | ⟨b19, _ | ⟨b20, _ | ⟨b21, _ | ⟨b22, _ | ⟨b23, _ | ⟨b24, _ | ⟨b25, _ | ⟨b26, _ | ⟨b27, _ | ⟨b28, _ | ⟨b29, _ | ⟨b30, _ | ⟨b31, _ | ⟨x, l⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at h
  exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, rfl⟩

theorem decodeFixed_map (bytes : List Nat) : decodeFixed bytes = (List.range' 0 16).map (fun i =>
    if i = 15 then (bytes.getD (2 * i) 0 + bytes.getD (2 * i + 1) 0 * 256) &&& 32767
    else bytes.getD (2 * i) 0 + bytes.getD (2 * i + 1) 0 * 256) := by
  unfold decodeFixed
  have gen : ∀ (xs acc : List Nat), xs.foldl (decodeStep bytes) acc = acc ++ xs.map (fun i =>
      if i = 15 then (bytes.getD (2 * i) 0 + bytes.getD (2 * i + 1) 0 * 256) &&& 32767
      else bytes.getD (2 * i) 0 + bytes.getD (2 * i + 1) 0 * 256) := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      rw [List.foldl_cons, ih]
      simp only [decodeStep, List.map_cons, List.append_assoc, List.cons_append, List.nil_append]
      congr 2
      rw [show x * 2 + 1 - 1 = 2 * x by omega, show x * 2 + 1 + 1 - 1 = 2 * x + 1 by omega]
  rw [gen]; rfl

theorem pair_mod {a b : Nat} (ha : a < 256) (hb : b < 256) : (a + b * 256) % 2 ^ 16 = a + b * 256 := by
  apply Nat.mod_eq_of_lt; omega

theorem top_pair {a b : Nat} (ha : a < 256) (_hb : b < 256) :
    (a + b * 256) % 32768 % 2 ^ 16 = a + b % 128 * 256 := by
  omega

theorem fv_decodeFixed (bytes : List Nat) (hl : bytes.length = 32) (hb : ∀ b ∈ bytes, b < 256) :
    fv (decodeFixed bytes) = leNum bytes % 2 ^ 255 := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, rfl⟩ := list32 bytes hl
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hb
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31⟩ := hb
  clear hl
  rw [decodeFixed_map, fv_eq_value]
  simp only [List.range', List.map, limbList, value, limbAt, List.getD_cons_succ, List.getD_cons_zero,
    Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Nat.reduceEqDiff, ↓reduceIte, List.getElem?_cons_succ,
    List.getElem?_cons_zero, leNum, limb_mask, top_mask, radix]
  rw [pair_mod h0 h1, pair_mod h2 h3, pair_mod h4 h5, pair_mod h6 h7, pair_mod h8 h9, pair_mod h10 h11, pair_mod h12 h13, pair_mod h14 h15, pair_mod h16 h17, pair_mod h18 h19, pair_mod h20 h21, pair_mod h22 h23, pair_mod h24 h25, pair_mod h26 h27, pair_mod h28 h29, top_pair h30 h31]
  omega

end NetCrypto.Field25519Impl
