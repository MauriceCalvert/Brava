import NetCrypto.P256Domain

/-!
`NetMontgomery` at any width: the ring of an odd modulus `m > 1` of
`w` limbs, as `montgomery(modulus)` builds it for RSA (and for the two
P-256 rings at `w = 8`).

* `negativeInverse_spec`: `negative_inverse` (five Newton steps from one)
  gives `-m0^(-1) mod 2^32` for every odd limb `m0`.
* `rInverse`: `R = 2^(32 w)` is invertible modulo an odd `m`, with the
  explicit inverse `((m + 1) / 2)^(32 w)`.
* `Rep`: a residue of `w` canonical limbs represents `x` when it is
  congruent to `x * R`. `multiply_rep`, `add_rep` and `power_rep` are the
  width-generic forms of the `P256Domain` theorems.
* `setupOne_value`, `setupRR_rep`: the ring setup of finding #2220. The
  residue of one is `R mod m`, reached from `2^(32 (w - 1)) < m` by 32
  doublings, and the squared radix represents `R` (its value is
  `R^2 mod m`), computed by `power_words` from the residue of two with the
  public exponent `32 w`.
-/
namespace NetCrypto.MontgomeryRing

open NetCrypto.P256Words NetCrypto.P256Domain NetCrypto.P256Scalar

local notation "radix" => (4294967296 : Nat)

/-! ### `negative_inverse` -/

/-- A natural number congruent to one modulo `n > 1`, stated through an
integer witness. -/
theorem mod_eq_one_of_int {x n : Nat} (n1 : 1 < n) (W : Int) (h : (x : Int) = 1 + (n : Int) * W) :
    x % n = 1 := by
  have Wnn : 0 ≤ W := by
    rcases Int.lt_or_le W 0 with neg | nn
    · exfalso
      have : (n : Int) * W ≤ (n : Int) * (-1) :=
        Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
    · exact nn
  have : x = 1 + n * W.toNat := by
    have e : ((1 + n * W.toNat : Nat) : Int) = 1 + (n : Int) * W := by
      push_cast; rw [Int.toNat_of_nonneg Wnn]
    omega
  rw [this, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt n1

/-- One Newton step: if `low * e ≡ 1 (mod M)` and `M * M ∣ 2^32`, the
step of `negative_inverse` gives `low * e' ≡ 1 (mod M * M)`. -/
theorem newton_step (low e M : Nat) (hM : M * M ∣ radix) (M1 : 1 < M) (h : (low * e) % M = 1) :
    (low * ((e * ((radix + 2 - (low * e) % radix) % radix)) % radix)) % (M * M) = 1 := by
  obtain ⟨r, hr⟩ := hM
  have n1 : 1 < M * M := by have := Nat.mul_le_mul M1 M1; omega
  generalize hR : (4294967296 : Nat) = R at hr ⊢
  -- name the quotients of every `%`
  generalize hs : low * e % R = s
  have aq := Nat.mod_add_div (low * e) R
  rw [hs] at aq
  generalize hq : low * e / R = q at aq
  have at1 := Nat.mod_add_div (low * e) M
  rw [h] at at1
  generalize ht : low * e / M = t at at1
  generalize hc : (R + 2 - s) % R = c
  have cq := Nat.mod_add_div (R + 2 - s) R
  rw [hc] at cq
  generalize hj : (R + 2 - s) / R = j at cq
  generalize hk : e * c / R = k
  have kq := Nat.mod_add_div (e * c) R
  rw [hk] at kq
  generalize hf : e * c % R = f at kq
  have sl : s ≤ R + 2 := by
    have : s < R := by rw [← hs]; exact Nat.mod_lt _ (by omega)
    omega
  -- integer forms
  have iR : (R : Int) = (M : Int) * M * r := by exact_mod_cast hr
  have ia : (low : Int) * e = 1 + (M : Int) * t := by exact_mod_cast at1.symm
  have ia' : (low : Int) * e = s + (R : Int) * q := by exact_mod_cast aq.symm
  have ic : (c : Int) + (R : Int) * j = (R : Int) + 2 - s := by
    have : c + R * j = R + 2 - s := cq
    omega
  have ik : (f : Int) + (R : Int) * k = (e : Int) * c := by exact_mod_cast kq
  refine mod_eq_one_of_int n1
    (-((t : Int) - M * r * q) ^ 2 + r * q * (2 - s) + (low : Int) * e * r * (1 - j) - low * r * k) ?_
  simp only [Int.natCast_mul]
  rw [iR] at ia' ic ik
  have ef : (f : Int) = (e : Int) * c - (M : Int) * M * r * k := by omega
  have ec : (c : Int) = (M : Int) * M * r + 2 - s - (M : Int) * M * r * j := by omega
  have es : (s : Int) = 1 + (M : Int) * t - (M : Int) * M * r * q := by omega
  rw [ef, ec, es]
  grind

/-- The Newton estimate of `negative_inverse` after `k` steps. -/
def newton (low k : Nat) : Nat :=
  (List.range k).foldl (fun estimate _ =>
    let lowProduct := (low * estimate) % radix
    let correction := (radix + 2 - lowProduct) % radix
    (estimate * correction) % radix) 1

theorem newton_succ (low k : Nat) :
    newton low (k + 1) = (newton low k * ((radix + 2 - (low * newton low k) % radix) % radix)) % radix := by
  simp only [newton, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem newton_iterate (low : Nat) (odd : low % 2 = 1) :
    ∀ k, k ≤ 5 → (low * newton low k) % (2 ^ (2 ^ k)) = 1 := by
  intro k
  induction k with
  | zero => intro _; simpa [newton] using odd
  | succ k ih =>
    intro hk
    rw [newton_succ]
    have step := newton_step low (newton low k) (2 ^ (2 ^ k)) ?_ ?_ (ih (by omega))
    · rw [← Nat.pow_add, ← Nat.two_mul, ← Nat.pow_succ'] at step
      exact step
    · rw [← Nat.pow_add, ← Nat.two_mul, ← Nat.pow_succ', show (4294967296 : Nat) = 2 ^ 32 by decide]
      apply Nat.pow_dvd_pow 2
      have : 2 ^ (k + 1) ≤ 2 ^ 5 := Nat.pow_le_pow_right (n := 2) (by decide) (by omega)
      omega
    · exact Nat.one_lt_pow (by have := Nat.two_pow_pos k; omega) (by decide)

theorem negativeInverse_newton (low : Nat) : negativeInverse low = (radix - newton low 5) % radix := rfl

/-- `negative_inverse` gives `-low^(-1) mod 2^32` for every odd `low`. -/
theorem negativeInverse_spec (low : Nat) (odd : low % 2 = 1) :
    (negativeInverse low * low) % radix = radix - 1 := by
  have h := newton_iterate low odd 5 (by decide)
  rw [show (2 : Nat) ^ (2 ^ 5) = radix by decide] at h
  have lt : newton low 5 < radix := by rw [newton_succ]; exact Nat.mod_lt _ (by decide)
  rw [negativeInverse_newton]
  generalize newton low 5 = est at h lt
  have pos : 0 < est := by
    rcases Nat.eq_zero_or_pos est with z | p
    · subst z; simp at h
    · exact p
  rw [Nat.mod_eq_of_lt (by omega : radix - est < radix)]
  have m1 := Nat.mod_add_div (low * est) radix
  rw [h] at m1
  generalize hW : low * est / radix = W at m1
  -- (radix - est) * low + 1 = radix * (low - W)
  have le : W ≤ low := by
    have : radix * W ≤ radix * low := by
      have : low * est ≤ low * radix := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_comm radix low]; omega
    exact Nat.le_of_mul_le_mul_left this (by decide)
  have e : (radix - est) * low + 1 = radix * (low - W) := by
    have h1 : (radix - est) * low + est * low = radix * low := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have h2 : radix * (low - W) + radix * W = radix * low := by
      rw [← Nat.mul_add, Nat.sub_add_cancel le]
    have h3 : est * low = 1 + radix * W := by rw [Nat.mul_comm]; omega
    omega
  have : ((radix - est) * low + 1) % radix = 0 := by rw [e]; exact Nat.mul_mod_right _ _
  generalize (radix - est) * low = X at this
  omega

/-! ### The ring and its representation -/

/-- The ring `montgomery(modulus)` returns: `w` limbs of an odd modulus
above one, and the reduction factor. -/
structure WRing where
  width : Nat
  modulus : List Nat
  factor : Nat
  wpos : 0 < width
  length : modulus.length = width
  limbs : Limbs modulus
  odd : val modulus % 2 = 1
  gt1 : 1 < val modulus
  inverse : (factor * modulus.headD 0) % radix = radix - 1

/-- `R = 2^(32 w)`. -/
def bigR (ring : WRing) : Nat := radix ^ ring.width

/-- An explicit inverse of `R`: `(m + 1) / 2` inverts two. -/
def rInv (ring : WRing) : Nat := ((val ring.modulus + 1) / 2) ^ (32 * ring.width)

theorem rInverse (ring : WRing) : (bigR ring * rInv ring) % val ring.modulus = 1 := by
  have m1 := ring.gt1
  have o := ring.odd
  have two : (2 * ((val ring.modulus + 1) / 2)) % val ring.modulus = 1 := by
    have : 2 * ((val ring.modulus + 1) / 2) = 1 + val ring.modulus * 1 := by omega
    rw [this, Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt m1
  unfold bigR rInv
  rw [show radix = 2 ^ 32 by decide, ← Nat.pow_mul, ← Nat.mul_pow, Nat.pow_mod, two, Nat.one_pow]
  exact Nat.mod_eq_of_lt m1

/-- A residue represents `x`: `w` canonical limbs congruent to `x * R`. -/
def Rep (ring : WRing) (r : List Nat) (x : Nat) : Prop :=
  r.length = ring.width ∧ Limbs r ∧ val r < val ring.modulus ∧
    Congruent (val ring.modulus) (val r) (x * bigR ring)

theorem pos (ring : WRing) : 0 < val ring.modulus := by have := ring.gt1; omega

/-- `multiply`: the product of represented values. -/
theorem multiply_rep (ring : WRing) {a b : List Nat} {x y : Nat}
    (ha : Rep ring a x) (hb : Rep ring b y) :
    Rep ring (multiplyWords ring.factor ring.modulus a b) (x * y) := by
  obtain ⟨la, lima, ra, ca⟩ := ha
  obtain ⟨lb, limb, rb, cb⟩ := hb
  obtain ⟨lt, len, lim, cong⟩ :=
    multiplyWords_value ring.factor ring.modulus a b ring.width ring.wpos ring.length la lb
      ring.limbs lima limb ring.inverse (pos ring) ra
  refine ⟨len, lim, lt, ?_⟩
  apply congruent_cancel (rInverse ring)
  have prod := congruent_mul ca cb
  have shape : x * bigR ring * (y * bigR ring) = x * y * bigR ring * bigR ring := by grind
  rw [shape] at prod
  exact congruent_trans cong prod

/-- `residue_add` (`add_mod`): the sum of represented values. -/
theorem add_rep (ring : WRing) {a b : List Nat} {x y : Nat}
    (ha : Rep ring a x) (hb : Rep ring b y) :
    Rep ring (addMod a b ring.modulus) (x + y) := by
  obtain ⟨la, lima, ra, ca⟩ := ha
  obtain ⟨lb, limb, rb, cb⟩ := hb
  obtain ⟨v, l, lim⟩ := addMod_value a b ring.modulus (by rw [la, ring.length]) (by rw [lb, ring.length])
    lima limb ring.limbs (pos ring) ra rb
  refine ⟨by rw [l, ring.length], lim, by rw [v]; exact Nat.mod_lt _ (pos ring), ?_⟩
  rw [v, Nat.add_mul]
  exact congruent_trans (congruent_mod _ _) (congruent_add ca cb)

/-- `add_mod` on canonical values: the value is the sum modulo `m`. -/
theorem addMod_val (ring : WRing) {a b : List Nat} (la : a.length = ring.width) (lb : b.length = ring.width)
    (lima : Limbs a) (limb : Limbs b) (ra : val a < val ring.modulus) (rb : val b < val ring.modulus) :
    val (addMod a b ring.modulus) = (val a + val b) % val ring.modulus ∧
      (addMod a b ring.modulus).length = ring.width ∧ Limbs (addMod a b ring.modulus) := by
  obtain ⟨v, l, lim⟩ := addMod_value a b ring.modulus (by rw [la, ring.length]) (by rw [lb, ring.length])
    lima limb ring.limbs (pos ring) ra rb
  exact ⟨v, by rw [l, ring.length], lim⟩

/-- `power_words(ring, base, exponent)`: square, then multiply by the base
when the bit is set, from the most significant bit of the first octet. -/
def powerWords (factor : Nat) (modulus : List Nat) (one base : List Nat) (exponent : List Nat) : List Nat :=
  (scalarBits exponent).foldl (fun result bit =>
    let squared := multiplyWords factor modulus result result
    if bit then multiplyWords factor modulus squared base else squared) one

/-- The P-256 model is this one at eight limbs. -/
theorem powerWords_p256 (ring : Ring) (one base exponent : List Nat) :
    P256Domain.powerWords ring one base exponent = powerWords ring.factor ring.modulus one base exponent := rfl

theorem power_rep (ring : WRing) {one base : List Nat} {x : Nat}
    (hone : Rep ring one 1) (hb : Rep ring base x)
    (exponent : List Nat) (octets : ∀ b ∈ exponent, b < 256) :
    Rep ring (powerWords ring.factor ring.modulus one base exponent) (x ^ bytesValue exponent) := by
  rw [← scalarBits_value exponent octets]
  have general : ∀ (bits : List Bool) (r : List Nat) (k : Nat), Rep ring r (x ^ k) →
      Rep ring (bits.foldl (fun result bit =>
        let squared := multiplyWords ring.factor ring.modulus result result
        if bit then multiplyWords ring.factor ring.modulus squared base else squared) r)
        (x ^ (bits.foldl (fun v b => 2 * v + if b then 1 else 0) k)) := by
    intro bits
    induction bits with
    | nil => intro r k h; exact h
    | cons bit rest ih =>
      intro r k h
      simp only [List.foldl_cons]
      apply ih
      have sq := multiply_rep ring h h
      rw [← Nat.pow_add, ← Nat.two_mul] at sq
      cases bit
      · simpa using sq
      · have m := multiply_rep ring sq hb
        rw [← Nat.pow_succ] at m
        simpa using m
  have := general (scalarBits exponent) one 0 (by simpa using hone)
  simpa [powerWords, bitsValue] using this

/-- Residue equality is equality of the represented values modulo `m`. -/
theorem rep_val (ring : WRing) {r : List Nat} {x : Nat} (h : Rep ring r x) :
    (val r * rInv ring) % val ring.modulus = x % val ring.modulus := by
  obtain ⟨_, _, _, c⟩ := h
  apply mod_eq_of_congruent
  have c2 := congruent_mul c (congruent_refl (val ring.modulus) (rInv ring))
  apply congruent_trans c2
  have one : Congruent (val ring.modulus) (bigR ring * rInv ring) 1 := by
    have := congruent_mod (val ring.modulus) (bigR ring * rInv ring)
    rw [rInverse] at this; exact congruent_symm this
  have := congruent_mul (congruent_refl (val ring.modulus) x) one
  rw [Nat.mul_one, ← Nat.mul_assoc] at this
  exact this

/-! ### Ring setup (finding #2220) -/

/-- The first residue of `montgomery`: `zero_words(width)` with the top
limb set to one, `2^(32 (w - 1))`. -/
def leading (width : Nat) : List Nat := zeros (width - 1) ++ [1]

/-- `k` doublings by `add_mod`. -/
def doubleN (modulus : List Nat) (k : Nat) (acc : List Nat) : List Nat :=
  (List.range k).foldl (fun acc _ => addMod acc acc modulus) acc

/-- `mont_one`: 32 doublings (`LIMB_BITS`) of the leading power. -/
def setupOne (modulus : List Nat) : List Nat := doubleN modulus 32 (leading modulus.length)

/-- The two octets of the public exponent `32 w`. -/
def radixPower (width : Nat) : List Nat := [(width * 32) >>> 8, (width * 32) &&& 255]

/-- `squared_radix`: `power_words` of the residue of two (one more
doubling) to the power `32 w`, with `mont_one` as the ring's one. -/
def setupRR (factor : Nat) (modulus : List Nat) : List Nat :=
  powerWords factor modulus (setupOne modulus)
    (addMod (setupOne modulus) (setupOne modulus) modulus) (radixPower modulus.length)

/-- `mont_one[width] = ONE` on `zero_words(width)`: the last limb set to one. -/
theorem leading_set (width : Nat) (hw : 0 < width) : leading width = (zeros width).set (width - 1) 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, width = k + 1 := ⟨width - 1, by omega⟩
  simp only [leading, zeros, Nat.add_sub_cancel, List.replicate_succ']
  rw [List.set_append_right _ _ (by simp)]
  simp

theorem leading_val (width : Nat) (hw : 0 < width) :
    val (leading width) = radix ^ (width - 1) ∧ (leading width).length = width ∧ Limbs (leading width) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [leading, val_append_single, val_zeros]
    simp [zeros]
  · simp [leading, zeros]; omega
  · intro v hv
    simp only [leading, zeros, List.mem_append, List.mem_replicate, List.mem_singleton] at hv
    omega

/-- `m` is at least `2^(32 (w - 1))` (its top limb is not zero), odd and
above one, so `2^(32 (w - 1)) < m`. -/
theorem leading_lt (ring : WRing) (top : radix ^ (ring.width - 1) ≤ val ring.modulus) :
    radix ^ (ring.width - 1) < val ring.modulus := by
  rcases Nat.lt_or_eq_of_le top with lt | eq
  · exact lt
  · exfalso
    have o := ring.odd
    have g := ring.gt1
    rw [← eq] at o g
    rcases (by omega : ring.width - 1 = 0 ∨ 0 < ring.width - 1) with z | p
    · rw [z] at g; simp at g
    · obtain ⟨k, hk⟩ : ∃ k, ring.width - 1 = k + 1 := ⟨ring.width - 2, by omega⟩
      rw [hk, Nat.pow_succ, Nat.mul_mod, show 4294967296 % 2 = 0 by decide, Nat.mul_zero,
        Nat.zero_mod] at o
      omega

/-- Doubling a canonical value `k` times by `add_mod`. -/
theorem doublings (ring : WRing) : ∀ (k : Nat) (acc : List Nat), acc.length = ring.width → Limbs acc →
    val acc < val ring.modulus →
    val (doubleN ring.modulus k acc) = (val acc * 2 ^ k) % val ring.modulus ∧
      (doubleN ring.modulus k acc).length = ring.width ∧ Limbs (doubleN ring.modulus k acc) := by
  intro k
  induction k with
  | zero => intro acc l lim lt; simp [doubleN, Nat.mod_eq_of_lt lt, l, lim]
  | succ k ih =>
    intro acc l lim lt
    obtain ⟨v, l', lim'⟩ := ih acc l lim lt
    have step : doubleN ring.modulus (k + 1) acc =
        addMod (doubleN ring.modulus k acc) (doubleN ring.modulus k acc) ring.modulus := by
      simp only [doubleN, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [step]
    generalize doubleN ring.modulus k acc = fin at v l' lim'
    have flt : val fin < val ring.modulus := by rw [v]; exact Nat.mod_lt _ (pos ring)
    obtain ⟨v2, l2, lim2⟩ := addMod_val ring l' l' lim' lim' flt flt
    refine ⟨?_, l2, lim2⟩
    rw [v2, v, ← Nat.two_mul, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.pow_succ]
    congr 1; grind

/-- `mont_one` is `R mod m`, so it represents one. -/
theorem setupOne_value (ring : WRing) (top : radix ^ (ring.width - 1) ≤ val ring.modulus) :
    val (setupOne ring.modulus) = bigR ring % val ring.modulus ∧ Rep ring (setupOne ring.modulus) 1 := by
  obtain ⟨lv, ll, llim⟩ := leading_val ring.width ring.wpos
  have llt := leading_lt ring top
  rw [← lv] at llt
  obtain ⟨v, l, lim⟩ := doublings ring 32 (leading ring.width) ll llim llt
  have shape : setupOne ring.modulus = doubleN ring.modulus 32 (leading ring.width) := by
    rw [setupOne, ring.length]
  rw [← shape] at v l lim
  have Rv : val (leading ring.width) * 2 ^ 32 = bigR ring := by
    rw [lv, bigR, show (2 : Nat) ^ 32 = radix by decide, ← Nat.pow_succ, show (ring.width - 1).succ = ring.width by have := ring.wpos; omega]
  have v' : val (setupOne ring.modulus) = bigR ring % val ring.modulus := Rv ▸ v
  refine ⟨v', l, lim, by rw [v']; exact Nat.mod_lt _ (pos ring), ?_⟩
  rw [v', Nat.one_mul]; exact congruent_mod _ _

theorem radixPower_value (width : Nat) (hw : width ≤ 256) :
    bytesValue (radixPower width) = 32 * width ∧ ∀ b ∈ radixPower width, b < 256 := by
  have hi : (width * 32) >>> 8 = width * 32 / 256 := Nat.shiftRight_eq_div_pow _ 8
  have lo : (width * 32) &&& 255 = width * 32 % 256 := Nat.and_two_pow_sub_one_eq_mod _ 8
  simp only [radixPower, hi, lo, bytesValue, List.foldl_cons, List.foldl_nil, List.mem_cons,
    List.not_mem_nil, or_false]
  refine ⟨by omega, ?_⟩
  rintro b (rfl | rfl) <;> omega

/-- `squared_radix` represents `R`: its value is `R^2 mod m`. -/
theorem setupRR_rep (ring : WRing) (top : radix ^ (ring.width - 1) ≤ val ring.modulus) (hw : ring.width ≤ 256) :
    Rep ring (setupRR ring.factor ring.modulus) (bigR ring) := by
  obtain ⟨_, one⟩ := setupOne_value ring top
  have two := add_rep ring one one
  have p := power_rep ring one two (radixPower ring.width) (radixPower_value ring.width hw).2
  rw [(radixPower_value ring.width hw).1, show (1 + 1) ^ (32 * ring.width) = bigR ring by
    rw [bigR, show radix = 2 ^ 32 by decide, ← Nat.pow_mul]] at p
  simpa only [setupRR, ring.length] using p

end NetCrypto.MontgomeryRing
