import NetCrypto.MontgomeryBytes

/-!
`montgomery`, `from_bytes`, `to_bytes` and `power_from_bytes` of
`standard_source/NetMontgomery/net_montgomery.brava` at any width, and
RFC 8017 §4 `I2OSP` / `OS2IP`.

* `montgomery_some`: `montgomery(bytes)` accepts exactly the octet
  strings of 1 to 1024 octets, without a leading zero octet, whose value
  `m` is odd and above one; the ring it returns is a `WRing` of value `m`
  whose one represents 1 and whose squared radix represents `R`
  (finding #2220 setup).
* `fromBytes_spec`: `from_bytes` accepts exactly the encodings of at most
  `4 w` octets whose value is below `m`, and represents that value.
* `toBytes_spec`: `to_bytes` of a representative of `x` is
  `I2OSP(x mod m, size)`, failing exactly when `I2OSP` fails.
* `powerFromBytes_spec`: `power_from_bytes(ring, s, e)` represents
  `s^e` when `s < m`, and fails when `s ≥ m` (RFC 8017 RSAVP1 step 1).
-/
namespace NetCrypto.MontgomeryImpl

open NetCrypto.P256Words NetCrypto.P256Domain NetCrypto.P256Scalar NetCrypto.P256Encode
open NetCrypto.MontgomeryRing NetCrypto.MontgomeryBytes

local notation "radix" => (4294967296 : Nat)

/-! ### RFC 8017 §4.1, §4.2 -/

/-- `I2OSP(x, xLen)`: `none` ("integer too large") when `x ≥ 256^xLen`;
otherwise the digits `x_(xLen-1) … x_0` of `x` in base 256. -/
def i2ospDigits (x : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => i2ospDigits (x / 256) n ++ [x % 256]

def i2osp (x xLen : Nat) : Option (List Nat) :=
  if 256 ^ xLen ≤ x then none else some (i2ospDigits x xLen)

/-- `OS2IP(X) = Σ X_(xLen-i) 256^(i-1)`. -/
def os2ip (X : List Nat) : Nat := X.foldl (fun acc o => acc * 256 + o) 0

theorem os2ip_eq (X : List Nat) : os2ip X = bytesValue X := by
  unfold os2ip bytesValue
  congr 1; funext acc o; rw [Nat.mul_comm]

theorem i2ospDigits_length (x n : Nat) : (i2ospDigits x n).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [i2ospDigits, ih]

theorem i2ospDigits_octets (x n : Nat) : ∀ o ∈ i2ospDigits x n, o < 256 := by
  induction n generalizing x with
  | zero => simp [i2ospDigits]
  | succ n ih =>
    intro o h
    simp only [i2ospDigits, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · exact ih _ o h
    · exact Nat.mod_lt _ (by decide)

theorem bytesValue_i2ospDigits (x n : Nat) : bytesValue (i2ospDigits x n) = x % 256 ^ n := by
  induction n generalizing x with
  | zero => simp [i2ospDigits, bytesValue, Nat.mod_one]
  | succ n ih =>
    rw [i2ospDigits, bytesValue_append, ih, Nat.pow_succ']
    simp only [List.length_singleton, Nat.pow_one]
    have : bytesValue [x % 256] = x % 256 := by simp [bytesValue]
    rw [this, Nat.mod_mul]
    omega

/-- Octets are their own `I2OSP`: an octet string of length `n` is the
only one of that length with its value. -/
theorem i2ospDigits_bytesValue_n : ∀ (n : Nat) (L : List Nat), L.length = n → (∀ o ∈ L, o < 256) →
    i2ospDigits (bytesValue L) n = L
  | 0, L, hl, _ => by rw [List.eq_nil_of_length_eq_zero hl]; rfl
  | n + 1, L, hl, h => by
    obtain ⟨init, last, rfl⟩ : ∃ init last, L = init ++ [last] := by
      rcases List.eq_nil_or_concat L with e | ⟨I, b, e⟩
      · rw [e] at hl; simp at hl
      · exact ⟨I, b, by rw [e, List.concat_eq_append]⟩
    have il : init.length = n := by simp at hl; omega
    have hl' : last < 256 := h last (by simp)
    have hi : ∀ o ∈ init, o < 256 := fun o ho => h o (by simp [ho])
    rw [i2ospDigits, bytesValue_append]
    simp only [List.length_singleton, Nat.pow_one]
    have b : bytesValue [last] = last := by simp [bytesValue]
    rw [b, show (bytesValue init * 256 + last) / 256 = bytesValue init by omega,
      show (bytesValue init * 256 + last) % 256 = last by omega, i2ospDigits_bytesValue_n n init il hi]

theorem i2ospDigits_bytesValue (L : List Nat) (h : ∀ o ∈ L, o < 256) :
    i2ospDigits (bytesValue L) L.length = L := i2ospDigits_bytesValue_n _ L rfl h

theorem i2osp_unique (L : List Nat) (octets : ∀ o ∈ L, o < 256) :
    i2osp (bytesValue L) L.length = some L := by
  unfold i2osp
  rw [if_neg (by have := bytesValue_lt L octets; omega), i2ospDigits_bytesValue L octets]

/-! ### The ring -/

/-- The fields of a `Montgomery` object. -/
structure Mont where
  modulus : List Nat
  width : Nat
  factor : Nat
  rawOne : List Nat
  one : List Nat
  rr : List Nat

/-- `montgomery(modulus)`. -/
def montgomery (bytes : List Nat) : Option Mont :=
  if bytes.length = 0 ∨ 1024 < bytes.length ∨ bytes.headD 0 = 0 then none
  else
    let width := (bytes.length + 4 - 1) / 4
    let words := decodeWords bytes width
    let low := words.headD 0
    if low &&& 1 = 0 ∨ (width = 1 ∧ low ≤ 1) then none
    else
      let factor := negativeInverse low
      some ⟨words, width, factor, decodeWords [1] width, setupOne words, setupRR factor words⟩

/-- What the ring guarantees: a `WRing` on its limbs, of value `m`, whose
`one` and `rr` represent `1` and `R`, and whose raw one is the number 1. -/
structure Good (r : Mont) (m : Nat) : Prop where
  ring : ∃ g : WRing, g.modulus = r.modulus ∧ g.width = r.width ∧ g.factor = r.factor ∧
    Rep g r.one 1 ∧ Rep g r.rr (bigR g)
  value : val r.modulus = m
  width_le : r.width ≤ 256
  raw : val r.rawOne = 1 ∧ r.rawOne.length = r.width ∧ Limbs r.rawOne

theorem headD_val (ws : List Nat) (h : 0 < ws.length) : val ws % 2 = ws.headD 0 % 2 := by
  match ws, h with
  | w :: ws, _ => simp only [val, List.headD_cons]; omega

theorem headD_and_one (x : Nat) : x &&& 1 = x % 2 := Nat.and_two_pow_sub_one_eq_mod x 1

/-- `montgomery(bytes)` returns a ring exactly for the octet strings of 1
to 1024 octets that start with a non-zero octet and whose value is odd and
above one; the ring is `Good` for that value. -/
theorem montgomery_some (bytes : List Nat) (octets : ∀ b ∈ bytes, b < 256) :
    (montgomery bytes).isSome ↔ (1 ≤ bytes.length ∧ bytes.length ≤ 1024 ∧ bytes.headD 0 ≠ 0 ∧
      bytesValue bytes % 2 = 1 ∧ 1 < bytesValue bytes) := by
  unfold montgomery
  by_cases pre : bytes.length = 0 ∨ 1024 < bytes.length ∨ bytes.headD 0 = 0
  · rw [if_pos pre]; simp only [Option.isSome_none, Bool.false_eq_true, false_iff]; omega
  · rw [if_neg pre]
    simp only
    have w1 : 1 ≤ (bytes.length + 4 - 1) / 4 := by omega
    obtain ⟨v, l, lim⟩ := decodeWords_value bytes octets ((bytes.length + 4 - 1) / 4) (by omega)
    have par := headD_val (decodeWords bytes ((bytes.length + 4 - 1) / 4)) (by rw [l]; omega)
    rw [v] at par
    rw [headD_and_one]
    by_cases bad : (decodeWords bytes ((bytes.length + 4 - 1) / 4)).headD 0 % 2 = 0 ∨
        ((bytes.length + 4 - 1) / 4 = 1 ∧ (decodeWords bytes ((bytes.length + 4 - 1) / 4)).headD 0 ≤ 1)
    · rw [if_pos bad]; simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
      intro ⟨_, _, _, odd, gt⟩
      rcases bad with e | ⟨w, low⟩
      · omega
      · -- one limb: the value is the limb
        have : val (decodeWords bytes ((bytes.length + 4 - 1) / 4)) =
            (decodeWords bytes ((bytes.length + 4 - 1) / 4)).headD 0 := by
          generalize decodeWords bytes ((bytes.length + 4 - 1) / 4) = ws at l
          rw [w] at l
          match ws, l with
          | [x], _ => simp [val]
        omega
    · rw [if_neg bad]; simp only [Option.isSome_some, true_iff]
      refine ⟨by omega, by omega, fun e => pre (Or.inr (Or.inr e)), by omega, ?_⟩
      rcases (by omega : (bytes.length + 4 - 1) / 4 = 1 ∨ 2 ≤ (bytes.length + 4 - 1) / 4) with w | w
      · have : val (decodeWords bytes ((bytes.length + 4 - 1) / 4)) =
            (decodeWords bytes ((bytes.length + 4 - 1) / 4)).headD 0 := by
          generalize decodeWords bytes ((bytes.length + 4 - 1) / 4) = ws at l
          rw [w] at l
          match ws, l with
          | [x], _ => simp [val]
        omega
      · -- at least five octets with a non-zero first one
        obtain ⟨b, rest, rfl⟩ : ∃ b rest, bytes = b :: rest := by
          match bytes, pre with
          | b :: rest, _ => exact ⟨b, rest, rfl⟩
          | [], h => simp at h
        have ge := bytesValue_ge b rest (fun e => pre (Or.inr (Or.inr e)))
        have rl : (b :: rest).length = rest.length + 1 := rfl
        have : 256 ≤ 256 ^ rest.length := Nat.le_self_pow (by omega) 256
        omega

theorem decodeWords_one (width : Nat) (hw : 1 ≤ width) :
    val (decodeWords [1] width) = 1 ∧ (decodeWords [1] width).length = width ∧ Limbs (decodeWords [1] width) := by
  obtain ⟨v, l, lim⟩ := decodeWords_value [1] (by simp) width (by simp; omega)
  exact ⟨by rw [v]; rfl, l, lim⟩

theorem montgomery_good (bytes : List Nat) (octets : ∀ b ∈ bytes, b < 256) (r : Mont)
    (h : montgomery bytes = some r) : Good r (bytesValue bytes) ∧ r.width = (bytes.length + 3) / 4 := by
  have some : (montgomery bytes).isSome := by rw [h]; rfl
  obtain ⟨len1, len2, head, odd, gt1⟩ := (montgomery_some bytes octets).mp some
  unfold montgomery at h
  rw [if_neg (by omega)] at h
  simp only at h
  split at h
  · simp at h
  · rename_i good
    simp only [Option.some.injEq] at h
    subst h
    have w1 : 1 ≤ (bytes.length + 4 - 1) / 4 := by omega
    obtain ⟨v, l, lim⟩ := decodeWords_value bytes octets ((bytes.length + 4 - 1) / 4) (by omega)
    have par := headD_val (decodeWords bytes ((bytes.length + 4 - 1) / 4)) (by rw [l]; omega)
    rw [v] at par
    have lowOdd : (decodeWords bytes ((bytes.length + 4 - 1) / 4)).headD 0 % 2 = 1 := by omega
    have lowLt : (decodeWords bytes ((bytes.length + 4 - 1) / 4)).headD 0 < radix := by
      generalize decodeWords bytes ((bytes.length + 4 - 1) / 4) = ws at l lim
      match ws, l with
      | x :: _, _ => exact lim x (by simp)
      | [], h => simp at h; omega
    let g : WRing := {
      width := (bytes.length + 4 - 1) / 4
      modulus := decodeWords bytes ((bytes.length + 4 - 1) / 4)
      factor := negativeInverse ((decodeWords bytes ((bytes.length + 4 - 1) / 4)).headD 0)
      wpos := w1
      length := l
      limbs := lim
      odd := by rw [v]; exact odd
      gt1 := by rw [v]; exact gt1
      inverse := negativeInverse_spec _ lowOdd }
    -- the top limb: m ≥ 256^(len - 1) ≥ radix^(w - 1)
    have top : radix ^ (g.width - 1) ≤ val g.modulus := by
      show radix ^ ((bytes.length + 4 - 1) / 4 - 1) ≤ val (decodeWords bytes ((bytes.length + 4 - 1) / 4))
      rw [v]
      obtain ⟨b, rest, rfl⟩ : ∃ b rest, bytes = b :: rest := by
        match bytes, len1 with
        | b :: rest, _ => exact ⟨b, rest, rfl⟩
      have ge := bytesValue_ge b rest (by simpa using head)
      have : radix ^ (((b :: rest).length + 4 - 1) / 4 - 1) ≤ 256 ^ rest.length := by
        rw [show radix = 256 ^ 4 by decide, ← Nat.pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by simp; omega)
      omega
    have one : Rep g (setupOne (decodeWords bytes ((bytes.length + 4 - 1) / 4))) 1 :=
      (setupOne_value g top).2
    have rr : Rep g (setupRR (negativeInverse ((decodeWords bytes ((bytes.length + 4 - 1) / 4)).headD 0))
        (decodeWords bytes ((bytes.length + 4 - 1) / 4))) (bigR g) :=
      setupRR_rep g top (show (bytes.length + 4 - 1) / 4 ≤ 256 by omega)
    refine ⟨⟨⟨g, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
    · rfl
    · rfl
    · rfl
    · dsimp only; exact one
    · dsimp only; exact rr
    · exact v
    · show (bytes.length + 4 - 1) / 4 ≤ 256; omega
    · exact decodeWords_one _ w1
    · show (bytes.length + 4 - 1) / 4 = (bytes.length + 3) / 4; omega

/-! ### `from_bytes` -/

/-- `from_bytes(ring, value)`. -/
def fromBytes (r : Mont) (value : List Nat) : Option (List Nat) :=
  if r.width * 4 < value.length then none
  else
    let words := decodeWords value r.width
    if (subLoop words r.modulus 0).2 = 0 then none
    else some (multiplyWords r.factor r.modulus words r.rr)

theorem fromBytes_spec (r : Mont) (m : Nat) (hr : Good r m) (value : List Nat)
    (octets : ∀ b ∈ value, b < 256) :
    ((fromBytes r value).isSome ↔ value.length ≤ 4 * r.width ∧ bytesValue value < m) ∧
    ∀ res, fromBytes r value = some res → ∃ g : WRing, g.modulus = r.modulus ∧ g.factor = r.factor ∧
      g.width = r.width ∧ Rep g res (bytesValue value) := by
  obtain ⟨⟨g, gm, gw, gf, gone, grr⟩, hv, _, _⟩ := hr
  unfold fromBytes
  by_cases long : r.width * 4 < value.length
  · rw [if_pos long]; refine ⟨by simp; omega, by simp⟩
  · rw [if_neg long]
    simp only
    obtain ⟨dv, dl, dlim⟩ := decodeWords_value value octets r.width (by omega)
    have lens : (decodeWords value r.width).length = r.modulus.length := by
      rw [dl, ← gm, g.length, gw]
    have mlim : Limbs r.modulus := gm ▸ g.limbs
    obtain ⟨sv, sb⟩ := subLoop_value (decodeWords value r.width) r.modulus 0 lens dlim mlim (by omega)
    obtain ⟨s0, s1⟩ := subLoop_spec (decodeWords value r.width) r.modulus lens dlim mlim
    by_cases nb : (subLoop (decodeWords value r.width) r.modulus 0).2 = 0
    · rw [if_pos nb]
      refine ⟨?_, by simp⟩
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_and, Nat.not_lt]
      intro _; have := (s0 nb).1; rw [dv, hv] at this; exact this
    · rw [if_neg nb]
      have one : (subLoop (decodeWords value r.width) r.modulus 0).2 = 1 := by omega
      have lt := (s1 one).1
      rw [dv, hv] at lt
      refine ⟨by simp; omega, ?_⟩
      intro res hres
      simp only [Option.some.injEq] at hres
      subst hres
      refine ⟨g, gm, gf, gw, ?_⟩
      obtain ⟨rl, rlim, rlt, rc⟩ := grr
      have ra : val (decodeWords value r.width) < val g.modulus := by rw [gm, dv, hv]; exact lt
      obtain ⟨plt, plen, plim, pc⟩ :=
        multiplyWords_value g.factor g.modulus (decodeWords value r.width) r.rr g.width g.wpos g.length
          (by rw [dl, gw]) (by rw [rl]) g.limbs dlim rlim g.inverse (pos g) ra
      rw [gm, gf] at plt plen plim pc
      refine ⟨by rw [plen, gw], plim, by rw [gm]; exact plt, ?_⟩
      apply congruent_cancel (rInverse g)
      rw [gm]
      apply congruent_trans pc
      have := congruent_mul (congruent_refl (val r.modulus) (bytesValue value)) (gm ▸ rc)
      rw [dv]
      apply congruent_trans this
      exact congruent_of_mod_eq (by rw [Nat.mul_assoc])

/-! ### `to_bytes` -/

theorem octets_length : ∀ (ws : List Nat), (octets ws).length = 4 * ws.length
  | [] => rfl
  | w :: ws => by simp only [octets, List.length_append, octetsOf_length, octets_length ws, List.length_cons]; omega

/-- `to_bytes(ring, value, size)`: leave the Montgomery domain, cut the
limbs into octets, keep the low `size` of them. -/
def toBytes (r : Mont) (value : List Nat) (size : Nat) : Option (List Nat) :=
  if value.length ≠ r.width ∨ r.width * 4 < size then none
  else select (octets (multiplyWords r.factor r.modulus value r.rawOne)) size

/-- `to_bytes` of a representative of `x` is `I2OSP(x mod m, size)`. -/
theorem toBytes_spec (r : Mont) (m : Nat) (hr : Good r m) (value : List Nat) (x : Nat)
    (g : WRing) (gm : g.modulus = r.modulus) (gf : g.factor = r.factor) (gw : g.width = r.width)
    (hx : Rep g value x) (size : Nat) (hs : size ≤ 4 * r.width) :
    toBytes r value size = i2osp (x % m) size := by
  obtain ⟨_, hv, _, rv, rl, rlim⟩ := hr
  obtain ⟨xl, xlim, xlt, xc⟩ := hx
  unfold toBytes
  rw [if_neg (by omega)]
  obtain ⟨plt, plen, plim, pc⟩ :=
    multiplyWords_value g.factor g.modulus value r.rawOne g.width g.wpos g.length xl (by rw [rl, gw])
      g.limbs xlim rlim g.inverse (pos g) xlt
  rw [gm, gf] at plt plen plim pc
  generalize multiplyWords r.factor r.modulus value r.rawOne = res at plt plen plim pc
  -- res ≡ x (mod m)
  have resx : val res = x % m := by
    have c : Congruent (val r.modulus) (val res) x := by
      apply congruent_cancel (gm ▸ rInverse g)
      apply congruent_trans pc
      rw [rv, Nat.mul_one]
      exact gm ▸ xc
    have := mod_eq_of_congruent c
    rw [Nat.mod_eq_of_lt plt, hv] at this
    exact this
  obtain ⟨some_iff, value_eq⟩ := to_bytes_spec res plim size (by rw [plen, gw]; exact hs)
  unfold i2osp
  rw [← resx]
  by_cases big : 256 ^ size ≤ val res
  · rw [if_pos big]
    cases hsel : select (octets res) size with
    | none => rfl
    | some out => exfalso; have := some_iff.mp (by rw [hsel]; rfl); omega
  · rw [if_neg big]
    cases hsel : select (octets res) size with
    | none => exfalso; have := some_iff.mpr (by omega); rw [hsel] at this; simp at this
    | some out =>
      have bv := value_eq out hsel
      -- the selection has `size` octets
      have outl : out.length = size := by
        unfold select at hsel
        split at hsel
        · simp at hsel
        · simp only [Option.some.injEq] at hsel
          subst hsel
          have : (octets res).length = 4 * res.length := octets_length res
          simp only [List.length_reverse, List.length_take]
          rw [this, plen, gw]; omega
      have outo : ∀ o ∈ out, o < 256 := by
        unfold select at hsel
        split at hsel
        · simp at hsel
        · simp only [Option.some.injEq] at hsel
          subst hsel
          intro o ho
          exact octets_lt res o (List.mem_of_mem_take (List.mem_reverse.mp ho))
      rw [← bytesValue_eq_beval] at bv
      have u := i2ospDigits_bytesValue out outo
      rw [bv, outl] at u
      rw [u]

/-! ### `power_from_bytes` -/

/-- `power_from_bytes(ring, encoded, exponent)`. -/
def powerFromBytes (r : Mont) (encoded exponent : List Nat) : Option (List Nat) :=
  match fromBytes r encoded with
  | none => none
  | some residue => some (powerWords r.factor r.modulus r.one residue exponent)

theorem powerFromBytes_spec (r : Mont) (m : Nat) (hr : Good r m) (encoded exponent : List Nat)
    (octets : ∀ b ∈ encoded, b < 256) (eOctets : ∀ b ∈ exponent, b < 256) :
    ((powerFromBytes r encoded exponent).isSome ↔ encoded.length ≤ 4 * r.width ∧ bytesValue encoded < m) ∧
    ∀ res, powerFromBytes r encoded exponent = some res → ∃ g : WRing, g.modulus = r.modulus ∧
      g.factor = r.factor ∧ g.width = r.width ∧ Rep g res (bytesValue encoded ^ bytesValue exponent) := by
  obtain ⟨iff, rep⟩ := fromBytes_spec r m hr encoded octets
  unfold powerFromBytes
  cases hf : fromBytes r encoded with
  | none => rw [hf] at iff; simp at iff ⊢; omega
  | some residue =>
    rw [hf] at iff
    refine ⟨by simp at iff ⊢; omega, ?_⟩
    intro res hres
    simp only [Option.some.injEq] at hres
    subst hres
    obtain ⟨g, gm, gf, gw, hg⟩ := rep residue hf
    obtain ⟨⟨g', gm', gw', gf', gone, _⟩, _, _, _⟩ := hr
    -- g and g' are the same ring data
    have one : Rep g r.one 1 := by
      obtain ⟨a, b, c, d⟩ := gone
      exact ⟨by rw [a, gw, ← gw'], b, by rw [gm, ← gm']; exact c,
        by rw [gm, ← gm', show MontgomeryRing.bigR g = MontgomeryRing.bigR g' by simp [MontgomeryRing.bigR, gw, gw']]; exact d⟩
    refine ⟨g, gm, gf, gw, ?_⟩
    rw [← gm, ← gf]
    exact power_rep g one hg exponent eOctets

end NetCrypto.MontgomeryImpl
