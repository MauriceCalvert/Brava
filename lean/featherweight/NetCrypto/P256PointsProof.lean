import NetCrypto.P256PointsImpl
import NetCrypto.P256Group
import NetCrypto.P256Setup
import NetCrypto.DerProof
import NetCrypto.HmacImpl

/-!
The value-level link of ECDSA P-256 verification: the word-level
transcriptions of `NetCrypto/P256PointsImpl.lean` compute the concrete
group operations, and `verify_ecdsa_sha256` is FIPS 186-5 §6.4.2.

(a) Residues and points. `Res ring w a`: the residue `w` represents the
element `a` of `Fin q`. On the rings `montgomery(PRIME)` and
`montgomery(ORDER)` builds, `multiply`, `residue_add`, `residue_subtract`,
`residue_select`, `zero_mask`, `residue_one`, `residue_zero` and
`residue_power` act on represented values as the field operations
(`res_mul` … `res_inv`). `double_point_correct`, `add_points_correct`
and `scalar_multiply_correct` lift `P256Points` and
`P256Group.scalar_multiply_correct_curve` to the words: `WRep wp P`
says the residues of `wp` form a Jacobian triple over `Fin p` that
`Represents` the affine point `P`.

(b) `affine_correct`: `affine` returns the 32-octet big-endian encodings of
the affine coordinates (`enc`), and `NONE` exactly at infinity.

(c) `public_key_point_correct`: `public_key_point` accepts exactly
`P256Protocol.publicKey`, and returns a representation of the decoded
point, which is on the curve.

(d) `verifyEcdsa_correct`: for every octet input with a signature of at
most `MAX_LENGTH` octets, `verify_ecdsa_sha256` on `p256_domain()` accepts
exactly when the public key is an uncompressed SEC 1 point on the curve,
the signature is the DER SEQUENCE of the INTEGERs `r`, `s`, and
`P256Protocol.verifySpec` (FIPS 186-5 §6.4.2) accepts on the concrete group
(`curveGroup`), with `e` the FIPS 180-4 SHA-256 digest of the message
(`Sha256Spec.sha256`) as an integer modulo `n`, and `w = invN s` the
inverse of `s` modulo `n` (`invN_spec`). The hash the source calls is
`Hash.sha_256(message).bytes`, that is `sha_256_bytes` (pinned by
`tools/check_p256_points.py` and `tools/check_tls_crypto.py`), modelled
by `Sha256Impl.sha256Bytes` and equal to `Sha256Spec.sha256` on octets
(`Sha256Impl.sha256Bytes_eq`).
-/
namespace NetCrypto.P256PointsProof

open Lean.Grind
open NetCrypto.P256Words NetCrypto.P256Domain NetCrypto.P256Scalar NetCrypto.P256Encode
open NetCrypto.MontgomeryRing NetCrypto.MontgomeryBytes NetCrypto.MontgomeryImpl
open NetCrypto.P256Points NetCrypto.P256Field NetCrypto.P256Group NetCrypto.P256Protocol
open NetCrypto.P256PointsImpl

local notation "radix" => (4294967296 : Nat)

/-! ### Rings -/

/-- A `Montgomery` object that is the ring `ring` of `P256Domain`. -/
structure Fits (ring : P256Domain.Ring) (r : Mont) : Prop where
  modulus : r.modulus = ring.modulus
  factor : r.factor = ring.factor
  width : r.width = 8
  one : MRep ring.modulus r.one 1
  rr : MRep ring.modulus r.rr P256Domain.bigR
  good : Good r (val ring.modulus)

theorem prime_octets : ∀ b ∈ PRIME, b < 256 := by decide
theorem order_octets : ∀ b ∈ ORDER, b < 256 := by decide

theorem hqP : val ringP.modulus = p := modulusP_value.1
theorem hqN : val ringN.modulus = n := modulusN_value.1

theorem fits_field {r : Mont} (h : montgomery PRIME = some r) : Fits ringP r := by
  obtain ⟨r', h', m, f, o, rr⟩ := P256Setup.field_setup
  rw [h] at h'
  cases h'
  obtain ⟨g, w⟩ := montgomery_good PRIME prime_octets r h
  refine ⟨m, f, by rw [w]; rfl, o, rr, ?_⟩
  rw [hqP, ← bytesValue_prime]; exact g

theorem fits_order {r : Mont} (h : montgomery ORDER = some r) : Fits ringN r := by
  obtain ⟨r', h', m, f, o, rr⟩ := P256Setup.order_setup
  rw [h] at h'
  cases h'
  obtain ⟨g, w⟩ := montgomery_good ORDER order_octets r h
  refine ⟨m, f, by rw [w]; rfl, o, rr, ?_⟩
  rw [hqN, ← bytesValue_order]; exact g

/-! ### Represented values -/

/-- The residue `w` represents the element `a` of `Fin q`. -/
def Res (ring : P256Domain.Ring) {q : Nat} (w : List Nat) (a : Fin q) : Prop :=
  MRep ring.modulus w a.val

theorem mrep_congr {M w : List Nat} {x y : Nat} (h : MRep M w x) (e : x % val M = y % val M) :
    MRep M w y := by
  obtain ⟨l, lim, lt, c⟩ := h
  exact ⟨l, lim, lt, congruent_trans c (congruent_mul (congruent_of_mod_eq e) (congruent_refl _ _))⟩

theorem toF_val (q : Nat) [OddPrime q] (a : Fin q) : toF q a.val = a :=
  Fin.ext (by simp [toF, Nat.mod_eq_of_lt a.isLt])

theorem toF_val_eq (q : Nat) [OddPrime q] (x : Nat) : (toF q x).val = x % q := by
  simp [toF]

section generic
variable {ring : P256Domain.Ring} {r : Mont} {q : Nat} [OddPrime q]

theorem res_canon {w : List Nat} {a : Fin q} (h : Res ring w a) : w.length = 8 ∧ Limbs w :=
  ⟨h.1, h.2.1⟩

theorem res_of_mrep (hq : val ring.modulus = q) {w : List Nat} {x : Nat} (h : MRep ring.modulus w x) :
    Res ring w (toF q x) :=
  mrep_congr h (by rw [toF_val_eq, hq, Nat.mod_mod])

theorem res_mul (hf : Fits ring r) (hq : val ring.modulus = q) {w v : List Nat} {a b : Fin q}
    (ha : Res ring w a) (hb : Res ring v b) : Res ring (multiply r w v) (a * b) := by
  unfold Res multiply at *
  rw [hf.factor, hf.modulus]
  refine mrep_congr (multiply_rep ring ha hb) ?_
  rw [hq, Fin.val_mul, Nat.mod_mod]

theorem res_add (hf : Fits ring r) (hq : val ring.modulus = q) {w v : List Nat} {a b : Fin q}
    (ha : Res ring w a) (hb : Res ring v b) : Res ring (residueAdd r w v) (a + b) := by
  unfold Res residueAdd at *
  rw [hf.modulus]
  refine mrep_congr (add_rep ring ha hb) ?_
  rw [hq, Fin.val_add, Nat.mod_mod]

theorem res_sub (hf : Fits ring r) (hq : val ring.modulus = q) {w v : List Nat} {a b : Fin q}
    (ha : Res ring w a) (hb : Res ring v b) : Res ring (residueSub r w v) (a - b) := by
  unfold Res residueSub at *
  rw [hf.modulus]
  obtain ⟨z, hc, hz⟩ := subtract_rep ring ha hb
  refine mrep_congr hz ?_
  have m := mod_eq_of_congruent hc
  rw [hq] at m
  have t := toF_sub q m
  rw [toF_val, toF_val] at t
  have := congrArg Fin.val t
  rw [toF_val_eq] at this
  rw [hq, this, Nat.mod_eq_of_lt (a - b).isLt]

theorem res_eq (hq : val ring.modulus = q) {w v : List Nat} {a b : Fin q}
    (ha : Res ring w a) (hb : Res ring v b) : w = v ↔ a = b := by
  rw [mrep_eq_iff ring ha hb, hq, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt, Fin.ext_iff]

theorem zeros_res (hq : val ring.modulus = q) : Res ring (zeros 8) (0 : Fin q) := by
  refine ⟨by simp [zeros], ?_, ?_, ⟨0, 0, ?_⟩⟩
  · intro w hw
    rw [show zeros 8 = List.replicate 8 0 from rfl] at hw
    rw [List.eq_of_mem_replicate hw]; decide
  · rw [val_zeros]; exact ring.pos
  · simp [val_zeros]

theorem val_eq_zero_iff_zeros {w : List Nat} (l : w.length = 8) : val w = 0 ↔ w = zeros 8 := by
  constructor
  · intro h
    have all := (val_eq_zero_iff w).mp h
    rw [show zeros 8 = List.replicate 8 0 from rfl, List.eq_replicate_iff]
    exact ⟨l, all⟩
  · intro h; rw [h, val_zeros]

theorem res_zeroMask (hq : val ring.modulus = q) {w : List Nat} {a : Fin q} (ha : Res ring w a) :
    zeroMask w = if a = 0 then 1 else 0 := by
  rw [zeroMask_eq w ha.2.1]
  have e := res_eq hq ha (zeros_res hq)
  by_cases h : a = 0
  · rw [if_pos h, if_pos ((val_eq_zero_iff_zeros ha.1).mpr (e.mpr h))]
  · rw [if_neg h, if_neg (fun z => h (e.mp ((val_eq_zero_iff_zeros ha.1).mp z)))]

theorem res_one (hf : Fits ring r) (hq : val ring.modulus = q) : Res ring (residueOne r) (1 : Fin q) := by
  have l : r.one.length = r.width := by rw [hf.one.1, hf.width]
  unfold residueOne fitWords
  rw [if_pos l]
  refine mrep_congr hf.one ?_
  rw [hq, val_one, Nat.mod_eq_of_lt (by have := (inferInstance : OddPrime q).odd; omega)]

theorem res_zero (hf : Fits ring r) (hq : val ring.modulus = q) : Res ring (residueZero r) (0 : Fin q) := by
  unfold residueZero; rw [hf.width]; exact zeros_res hq

theorem selectWords_eq (a b : List Nat) (la : a.length = 8) (lb : b.length = 8) (ha : Limbs a)
    (hb : Limbs b) (flag : Nat) : selectWords a b 8 flag = if flag % 2 = 1 then b else a := by
  unfold selectWords fitWords
  rw [if_pos la, if_pos lb]
  have en : flag &&& 1 = flag % 2 := Nat.and_one_is_mod flag
  have mask : ∀ x, x < radix → x &&& LIMB_MASK = x := by
    intro x hx
    rw [show LIMB_MASK = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt hx
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range]; split <;> simp [la, lb]
  · intro i h1 h2
    have hi : i < 8 := by simpa using h1
    simp only [List.getElem_map, List.getElem_range, limbAtW, Nat.add_sub_cancel]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < a.length),
      List.getElem?_eq_getElem (by omega : i < b.length), Option.getD_some]
    have ai : a[i] < radix := ha _ (List.getElem_mem _)
    have bi : b[i] < radix := hb _ (List.getElem_mem _)
    rw [mask _ ai, mask _ bi, en]
    by_cases f : flag % 2 = 1
    · simp only [f, Nat.mul_one, ite_true]
      rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, Nat.mod_eq_of_lt bi]
    · have f0 : flag % 2 = 0 := by omega
      simp only [f0, Nat.mul_zero, Nat.xor_zero, f, ite_false, Nat.mod_eq_of_lt ai]
      rfl

theorem res_select (hf : Fits ring r) {w v : List Nat} {a b : Fin q}
    (ha : Res ring w a) (hb : Res ring v b) (flag : Nat) :
    residueSelect r w v flag = if flag % 2 = 1 then v else w := by
  unfold residueSelect; rw [hf.width]
  exact selectWords_eq w v ha.1 hb.1 ha.2.1 hb.2.1 flag

/-- `residue_power` with a public exponent: the power of the represented value. -/
theorem res_power (hf : Fits ring r) (hq : val ring.modulus = q) {w : List Nat} {a : Fin q}
    (ha : Res ring w a) (e : List Nat) (octets : ∀ b ∈ e, b < 256) :
    MRep ring.modulus (residuePower r w e) (a.val ^ bytesValue e) := by
  unfold residuePower
  rw [hf.factor, hf.modulus, ← powerWords_p256]
  have one := res_one hf hq
  unfold Res at one
  rw [val_one] at one
  exact powerWords_rep ring one ha e octets

/-- `residue_power` with `q - 2`: the field inverse (`instField` inverts by
the power `q - 2`). -/
theorem res_inv (hf : Fits ring r) (hq : val ring.modulus = q) {w : List Nat} {a : Fin q}
    (ha : Res ring w a) (e : List Nat) (octets : ∀ b ∈ e, b < 256) (minusTwo : bytesValue e + 2 = q) :
    Res ring (residuePower r w e) a⁻¹ := by
  refine mrep_congr (res_power hf hq ha e octets) ?_
  show _ = (a ^ (q - 2)).val % _
  rw [Fin.val_pow, hq, Nat.mod_mod, show bytesValue e = q - 2 by omega]

/-- `to_bytes(ring, w, 32)` of a representative of `a`: the 32 octets of `a`. -/
theorem res_toBytes (hf : Fits ring r) (hq : val ring.modulus = q) (small : q ≤ 256 ^ 32)
    {w : List Nat} {a : Fin q} (ha : Res ring w a) :
    toBytes r w P256_SCALAR_BYTES = some (i2ospDigits a.val 32) := by
  obtain ⟨⟨g, gm, gw, gf, _, _⟩, _, _, _⟩ := hf.good
  have g8 : g.width = 8 := by rw [gw, hf.width]
  have rep : Rep g w a.val := by
    obtain ⟨l, lim, lt, c⟩ := ha
    refine ⟨by rw [l, g8], lim, by rw [gm, hf.modulus]; exact lt, ?_⟩
    rw [gm, hf.modulus, show MontgomeryRing.bigR g = P256Domain.bigR by simp [MontgomeryRing.bigR, g8, P256Domain.bigR]]
    exact c
  show toBytes r w 32 = _
  rw [toBytes_spec r _ hf.good w a.val g gm gf gw rep 32 (by rw [hf.width]; decide)]
  unfold i2osp
  rw [hq, Nat.mod_eq_of_lt a.isLt, if_neg (by have := a.isLt; omega)]

/-- `from_bytes(ring, value)`: accepted exactly below the modulus, and the
result represents the value. -/
theorem res_fromBytes (hf : Fits ring r) (hq : val ring.modulus = q) (value : List Nat)
    (octets : ∀ b ∈ value, b < 256) :
    ((fromBytes r value).isSome ↔ value.length ≤ 32 ∧ bytesValue value < q) ∧
      ∀ w, fromBytes r value = some w → Res ring w (toF q (bytesValue value)) := by
  obtain ⟨iff, rep⟩ := fromBytes_spec r _ hf.good value octets
  refine ⟨by rw [iff, hf.width, hq], fun w hw => ?_⟩
  obtain ⟨g, gm, _, gw, hg⟩ := rep w hw
  have g8 : g.width = 8 := by rw [gw, hf.width]
  have m := P256Setup.rep_mrep g g8 w _ hg
  rw [gm, hf.modulus] at m
  exact res_of_mrep hq m

/-- `from_bytes_reduced(ring, value)` on at most 32 octets below twice the
modulus: the reduced value is accepted and represented. -/
theorem res_fromBytesReduced (hf : Fits ring r) (hq : val ring.modulus = q) (value : List Nat)
    (octets : ∀ b ∈ value, b < 256) (len : value.length ≤ 32) (small : bytesValue value < 2 * q)
    (fits : q ≤ 256 ^ 32) :
    ∃ w, fromBytesReduced r value = some w ∧ Res ring w (toF q (bytesValue value)) := by
  have mlim : Limbs r.modulus := hf.modulus ▸ ring.limbs
  have mlen : r.modulus.length = 8 := hf.modulus ▸ ring.length
  have mval : val r.modulus = q := hf.modulus ▸ hq
  obtain ⟨dv, dl, dlim⟩ := decodeWords_value value octets 8 len
  obtain ⟨rv, rl, rlim⟩ := P256Words.reduce_value (decodeWords value 8) r.modulus 0 (by rw [dl, mlen])
    dlim mlim (by omega) (by rw [mval]; have := (inferInstance : OddPrime q).odd; omega)
    (by rw [dv, mval]; omega)
  rw [dv, mval, Nat.zero_mul, Nat.add_zero] at rv
  -- the reduced words are the decoding of the 32 octets of `value mod q`
  obtain ⟨v, hv⟩ : ∃ v, v = bytesValue value % q := ⟨_, rfl⟩
  rw [← hv] at rv
  have vq : v < q := by rw [hv]; exact Nat.mod_lt _ (by have := (inferInstance : OddPrime q).odd; omega)
  obtain ⟨ev, el, elim⟩ := decodeWords_value (i2ospDigits v 32) (i2ospDigits_octets v 32) 8
    (by rw [i2ospDigits_length]; decide)
  rw [bytesValue_i2ospDigits, Nat.mod_eq_of_lt (by omega)] at ev
  have same : P256Words.reduce (decodeWords value 8) r.modulus 0 = decodeWords (i2ospDigits v 32) 8 :=
    P256Protocol.val_inj _ _ (by rw [rl, dl, el]) rlim elim (by rw [rv, ev])
  obtain ⟨iff, rep⟩ := res_fromBytes hf hq (i2ospDigits v 32) (i2ospDigits_octets v 32)
  have some : (fromBytes r (i2ospDigits v 32)).isSome := by
    rw [iff, i2ospDigits_length, bytesValue_i2ospDigits, Nat.mod_eq_of_lt (by omega)]
    exact ⟨Nat.le_refl _, vq⟩
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp some
  have eq : fromBytesReduced r value = fromBytes r (i2ospDigits v 32) := by
    unfold fromBytesReduced fromBytes
    rw [hf.width, i2ospDigits_length, if_neg (by omega : ¬ 8 * 4 < value.length),
      if_neg (by decide : ¬ 8 * 4 < 32)]
    simp only [same]
  refine ⟨w, eq.trans hw, ?_⟩
  have := rep w hw
  rw [bytesValue_i2ospDigits, Nat.mod_eq_of_lt (by omega)] at this
  have e : toF q v = toF q (bytesValue value) := by
    apply Fin.ext; rw [toF_val_eq, toF_val_eq, hv, Nat.mod_mod]
  rwa [e] at this

end generic

/-! ### The straight-line programs over abstract operations

`double_point` and the arithmetic of `add_points` are written once over
operations `mul`, `add`, `sub`; the word model and the field model are
both instances (`rfl`), and a relation preserved by the operations is
preserved by the program. -/

section gen
variable {α : Type} (mul add sub : α → α → α)

def doubleGen (x y z : α) : α × α × α :=
  let zz := mul z z
  let yy := mul y y
  let xy := mul x yy
  let crossed := mul (sub x zz) (add x zz)
  let triple := add (add crossed crossed) crossed
  let fourXy := add (add xy xy) (add xy xy)
  let nextX := sub (mul triple triple) (add fourXy fourXy)
  let nextZ := sub (sub (mul (add y z) (add y z)) yy) zz
  let yyyy := mul yy yy
  let y2 := add yyyy yyyy
  let y4 := add y2 y2
  let nextY := sub (mul triple (sub fourXy nextX)) (add y4 y4)
  (nextX, nextY, nextZ)

/-- The ordinary sum, `difference` and `rise` of `add_points`. -/
def addGen (x1 y1 z1 x2 y2 z2 : α) : (α × α × α) × α × α :=
  let leftZz := mul z1 z1
  let rightZz := mul z2 z2
  let leftX := mul x1 rightZz
  let rightX := mul x2 leftZz
  let leftY := mul y1 (mul z2 rightZz)
  let rightY := mul y2 (mul z1 leftZz)
  let difference := sub rightX leftX
  let fourSquared := mul (add difference difference) (add difference difference)
  let cubed := mul difference fourSquared
  let rise := add (sub rightY leftY) (sub rightY leftY)
  let shifted := mul leftX fourSquared
  let nextX := sub (sub (mul rise rise) cubed) (add shifted shifted)
  let nextY := sub (mul rise (sub shifted nextX)) (add (mul leftY cubed) (mul leftY cubed))
  let zSquare := mul (add z1 z2) (add z1 z2)
  let zDiff := sub (sub zSquare leftZz) rightZz
  ((nextX, nextY, mul zDiff difference), difference, rise)

/-- A relation on each component of two triples. -/
def Rel3 {β : Type} (R : α → β → Prop) (s : α × α × α) (t : β × β × β) : Prop :=
  R s.1 t.1 ∧ R s.2.1 t.2.1 ∧ R s.2.2 t.2.2

variable {β : Type} (R : α → β → Prop) (mulB addB subB : β → β → β)
  (hm : ∀ {a b x y}, R a x → R b y → R (mul a b) (mulB x y))
  (ha : ∀ {a b x y}, R a x → R b y → R (add a b) (addB x y))
  (hs : ∀ {a b x y}, R a x → R b y → R (sub a b) (subB x y))
include hm ha hs

theorem doubleGen_rel {x y z : α} {X Y Z : β} (hx : R x X) (hy : R y Y) (hz : R z Z) :
    Rel3 R (doubleGen mul add sub x y z) (doubleGen mulB addB subB X Y Z) := by
  have zz := hm hz hz
  have yy := hm hy hy
  have xy := hm hx yy
  have crossed := hm (hs hx zz) (ha hx zz)
  have triple := ha (ha crossed crossed) crossed
  have fourXy := ha (ha xy xy) (ha xy xy)
  have nextX := hs (hm triple triple) (ha fourXy fourXy)
  have nextZ := hs (hs (hm (ha hy hz) (ha hy hz)) yy) zz
  have yyyy := hm yy yy
  have y2 := ha yyyy yyyy
  have y4 := ha y2 y2
  have nextY := hs (hm triple (hs fourXy nextX)) (ha y4 y4)
  exact ⟨nextX, nextY, nextZ⟩

theorem addGen_rel {x1 y1 z1 x2 y2 z2 : α} {X1 Y1 Z1 X2 Y2 Z2 : β} (hx1 : R x1 X1) (hy1 : R y1 Y1)
    (hz1 : R z1 Z1) (hx2 : R x2 X2) (hy2 : R y2 Y2) (hz2 : R z2 Z2) :
    Rel3 R (addGen mul add sub x1 y1 z1 x2 y2 z2).1 (addGen mulB addB subB X1 Y1 Z1 X2 Y2 Z2).1 ∧
    R (addGen mul add sub x1 y1 z1 x2 y2 z2).2.1 (addGen mulB addB subB X1 Y1 Z1 X2 Y2 Z2).2.1 ∧
    R (addGen mul add sub x1 y1 z1 x2 y2 z2).2.2 (addGen mulB addB subB X1 Y1 Z1 X2 Y2 Z2).2.2 := by
  have leftZz := hm hz1 hz1
  have rightZz := hm hz2 hz2
  have leftX := hm hx1 rightZz
  have rightX := hm hx2 leftZz
  have leftY := hm hy1 (hm hz2 rightZz)
  have rightY := hm hy2 (hm hz1 leftZz)
  have difference := hs rightX leftX
  have fourSquared := hm (ha difference difference) (ha difference difference)
  have cubed := hm difference fourSquared
  have rise := ha (hs rightY leftY) (hs rightY leftY)
  have shifted := hm leftX fourSquared
  have nextX := hs (hs (hm rise rise) cubed) (ha shifted shifted)
  have nextY := hs (hm rise (hs shifted nextX)) (ha (hm leftY cubed) (hm leftY cubed))
  have zDiff := hs (hs (hm (ha hz1 hz2) (ha hz1 hz2)) leftZz) rightZz
  exact ⟨⟨nextX, nextY, hm zDiff difference⟩, difference, rise⟩

end gen

/-! The field model over `Fin p` is the program on the field operations. -/

def jOfTriple {F : Type} (t : F × F × F) : Jacobian F := ⟨t.1, t.2.1, t.2.2⟩
def wOfTriple (t : List Nat × List Nat × List Nat) : WPoint := ⟨t.1, t.2.1, t.2.2⟩

theorem double_gen (j : Jacobian (Fin p)) : ((double j).x, (double j).y, (double j).z) =
    doubleGen (fun a b : Fin p => a * b) (fun a b => a + b) (fun a b => a - b) j.x j.y j.z := by
  simp only [double, doubleGen, P256Points.square, P256Points.twice]

theorem addOrdinary_gen (l rt : Jacobian (Fin p)) : addOrdinary l rt =
    jOfTriple (addGen (fun a b : Fin p => a * b) (fun a b => a + b) (fun a b => a - b) l.x l.y l.z rt.x rt.y rt.z).1 := by
  simp only [addOrdinary, addGen, jOfTriple, P256Points.square, P256Points.twice]

theorem addDifference_gen (l rt : Jacobian (Fin p)) : addDifference l rt =
    (addGen (fun a b : Fin p => a * b) (fun a b => a + b) (fun a b => a - b) l.x l.y l.z rt.x rt.y rt.z).2.1 := by
  simp only [addDifference, addGen, P256Points.square]

theorem addRise_gen (l rt : Jacobian (Fin p)) : addRise l rt =
    (addGen (fun a b : Fin p => a * b) (fun a b => a + b) (fun a b => a - b) l.x l.y l.z rt.x rt.y rt.z).2.2 := by
  simp only [addRise, addGen, P256Points.square, P256Points.twice]

theorem add_eq (l rt : Jacobian (Fin p)) : add l rt =
    choose (choose (choose (addOrdinary l rt) (double l)
      (decide (addDifference l rt = 0) && decide (addRise l rt = 0))) l (decide (rt.z = 0))) rt
      (decide (l.z = 0)) := rfl

theorem doublePoint_gen (r : Mont) (wp : WPoint) :
    ((doublePoint r wp).x, (doublePoint r wp).y, (doublePoint r wp).z) =
      doubleGen (multiply r) (residueAdd r) (residueSub r) wp.x wp.y wp.z := by
  simp only [doublePoint, doubleGen, P256PointsImpl.square, P256PointsImpl.twice]

theorem addPoints_gen (r : Mont) (l rt : WPoint) : addPoints r l rt =
    choosePoint r (choosePoint r (choosePoint r
      (wOfTriple (addGen (multiply r) (residueAdd r) (residueSub r) l.x l.y l.z rt.x rt.y rt.z).1)
      (doublePoint r l)
      (zeroMask (addGen (multiply r) (residueAdd r) (residueSub r) l.x l.y l.z rt.x rt.y rt.z).2.1 &&&
        zeroMask (addGen (multiply r) (residueAdd r) (residueSub r) l.x l.y l.z rt.x rt.y rt.z).2.2))
      l (zeroMask rt.z)) rt (zeroMask l.z) := by
  simp only [addPoints, addGen, wOfTriple, P256PointsImpl.square, P256PointsImpl.twice]

/-! ### Points over the field -/

abbrev FR (w : List Nat) (a : Fin p) : Prop := Res ringP w a

/-- The residues of a word point represent the coordinates of a Jacobian
triple over `Fin p`. -/
def JRes (wp : WPoint) (j : Jacobian (Fin p)) : Prop := FR wp.x j.x ∧ FR wp.y j.y ∧ FR wp.z j.z

theorem jres_iff (wp : WPoint) (j : Jacobian (Fin p)) :
    JRes wp j ↔ Rel3 FR (wp.x, wp.y, wp.z) (j.x, j.y, j.z) := Iff.rfl

theorem jres_triple {s : List Nat × List Nat × List Nat} {t : Fin p × Fin p × Fin p} (h : Rel3 FR s t) :
    JRes (wOfTriple s) (jOfTriple t) := h

section points
variable {r : Mont} (hf : Fits ringP r)
include hf

theorem double_rep {wp : WPoint} {j : Jacobian (Fin p)} (h : JRes wp j) :
    JRes (doublePoint r wp) (double j) := by
  obtain ⟨hx, hy, hz⟩ := h
  rw [jres_iff, doublePoint_gen, double_gen]
  exact doubleGen_rel (multiply r) (residueAdd r) (residueSub r) FR (fun a b : Fin p => a * b)
    (fun a b => a + b) (fun a b => a - b) (fun h1 h2 => res_mul hf hqP h1 h2) (fun h1 h2 => res_add hf hqP h1 h2)
    (fun h1 h2 => res_sub hf hqP h1 h2) hx hy hz

theorem choose_rep {l rt : WPoint} {jl jr : Jacobian (Fin p)} (hl : JRes l jl) (hr : JRes rt jr)
    (flag : Nat) (c : Bool) (hc : flag % 2 = if c then 1 else 0) :
    JRes (choosePoint r l rt flag) (choose jl jr c) := by
  unfold choosePoint
  rw [res_select hf hl.1 hr.1, res_select hf hl.2.1 hr.2.1, res_select hf hl.2.2 hr.2.2]
  cases c
  · simp only [Bool.false_eq_true, ite_false] at hc
    simp only [hc, choose, Bool.false_eq_true, ite_false, Nat.zero_ne_one]
    exact hl
  · simp only [ite_true] at hc
    simp only [hc, choose, ite_true]
    exact hr

omit hf in
theorem and_flags (c1 c2 : Prop) [Decidable c1] [Decidable c2] :
    ((if c1 then 1 else 0) &&& (if c2 then 1 else 0)) % 2 = if (decide c1 && decide c2) then 1 else 0 := by
  by_cases h1 : c1 <;> by_cases h2 : c2 <;> simp [h1, h2]

omit hf in
theorem flag_zero {w : List Nat} {a : Fin p} (ha : FR w a) :
    zeroMask w % 2 = if decide (a = 0) then 1 else 0 := by
  rw [res_zeroMask hqP ha]; by_cases h : a = 0 <;> simp [h]

theorem add_rep {l rt : WPoint} {jl jr : Jacobian (Fin p)} (hl : JRes l jl) (hr : JRes rt jr) :
    JRes (addPoints r l rt) (add jl jr) := by
  obtain ⟨hx1, hy1, hz1⟩ := hl
  obtain ⟨hx2, hy2, hz2⟩ := hr
  obtain ⟨ho, hd, he⟩ := addGen_rel (multiply r) (residueAdd r) (residueSub r) FR
    (fun a b : Fin p => a * b) (fun a b => a + b) (fun a b => a - b) (fun h1 h2 => res_mul hf hqP h1 h2)
    (fun h1 h2 => res_add hf hqP h1 h2) (fun h1 h2 => res_sub hf hqP h1 h2) hx1 hy1 hz1 hx2 hy2 hz2
  rw [addPoints_gen, add_eq, addOrdinary_gen, addDifference_gen, addRise_gen]
  apply choose_rep hf _ ⟨hx2, hy2, hz2⟩ _ _ (flag_zero hz1)
  apply choose_rep hf _ ⟨hx1, hy1, hz1⟩ _ _ (flag_zero hz2)
  apply choose_rep hf (jres_triple ho) (double_rep hf ⟨hx1, hy1, hz1⟩)
  rw [res_zeroMask hqP hd, res_zeroMask hqP he]
  exact and_flags _ _

theorem one_rep : JRes ⟨residueOne r, residueOne r, residueZero r⟩ (⟨1, 1, 0⟩ : Jacobian (Fin p)) :=
  ⟨res_one hf hqP, res_one hf hqP, res_zero hf hqP⟩

omit hf in
theorem bit_flag (x : Nat) : ((x &&& 1) % 2) = if ((x &&& 1) == 1) then 1 else 0 := by
  rw [Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]

omit hf in
theorem foldl_flatMap' {α β γ : Type} (l : List α) (f : α → List β) (g : γ → β → γ) (init : γ) :
    (l.flatMap f).foldl g init = l.foldl (fun acc x => (f x).foldl g acc) init := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, List.foldl_append, ih]

theorem scalarMultiply_rep {base : WPoint} {jb : Jacobian (Fin p)} (hb : JRes base jb) (scalar : List Nat) :
    JRes (scalarMultiply r base scalar) (ladder jb (scalarBits scalar)) := by
  unfold scalarMultiply ladder scalarBits
  rw [foldl_flatMap']
  have inner : ∀ (octet : Nat) (is : List Nat) (w : WPoint) (j : Jacobian (Fin p)), JRes w j →
      JRes (is.foldl (fun result i =>
          choosePoint r (doublePoint r result) (addPoints r (doublePoint r result) base)
            ((octet >>> (OCTET_BITS - 1 - i)) &&& ONE_OCTET)) w)
        ((is.map fun i => (octet >>> (7 - i)) &&& 1 == 1).foldl (ladderStep jb) j) := by
    intro octet is
    induction is with
    | nil => intro w j h; exact h
    | cons i rest ih =>
      intro w j h
      simp only [List.foldl_cons, List.map_cons]
      apply ih
      have hd := double_rep hf h
      exact choose_rep hf hd (add_rep hf hd hb) _ _ (bit_flag (octet >>> (7 - i)))
  have outer : ∀ (os : List Nat) (w : WPoint) (j : Jacobian (Fin p)), JRes w j →
      JRes (os.foldl (fun result octet => (List.range OCTET_BITS).foldl (fun result i =>
          choosePoint r (doublePoint r result) (addPoints r (doublePoint r result) base)
            ((octet >>> (OCTET_BITS - 1 - i)) &&& ONE_OCTET)) result) w)
        (os.foldl (fun acc x => (octetBits x).foldl (ladderStep jb) acc) j) := by
    intro os
    induction os with
    | nil => intro w j h; exact h
    | cons o rest ih =>
      intro w j h
      simp only [List.foldl_cons]
      exact ih _ _ (inner o (List.range 8) w j h)
  exact outer scalar _ _ (one_rep hf)

end points

/-! ### (a) The word-level point operations compute the group operations -/

/-- The residues of `wp` represent a Jacobian triple over `Fin p` that
represents the affine point `P` (`P256Points.Represents`). -/
def WRep (wp : WPoint) (P : Point (Fin p)) : Prop := ∃ j, JRes wp j ∧ Represents j P

/-- `double_point` on the field ring computes `P + P`. -/
theorem double_point_correct {r : Mont} (hr : montgomery PRIME = some r) {wp : WPoint}
    {P : Point (Fin p)} (h : WRep wp P) : WRep (doublePoint r wp) (addSpec P P) := by
  obtain ⟨j, hj, hp⟩ := h
  exact ⟨_, double_rep (fits_field hr) hj, double_represents_p j P hp⟩

/-- `add_points` on the field ring computes `P + Q`, in every case. -/
theorem add_points_correct {r : Mont} (hr : montgomery PRIME = some r) {l rt : WPoint}
    {P Q : Point (Fin p)} (hl : WRep l P) (hq : WRep rt Q) : WRep (addPoints r l rt) (addSpec P Q) := by
  obtain ⟨jl, hjl, hpl⟩ := hl
  obtain ⟨jr, hjr, hpr⟩ := hq
  exact ⟨_, add_rep (fits_field hr) hjl hjr, add_represents_p jl jr P Q hpl hpr⟩

/-- `choose_point` keeps the representation of the selected operand. -/
theorem choose_point_correct {r : Mont} (hr : montgomery PRIME = some r) {l rt : WPoint}
    {P Q : Point (Fin p)} (hl : WRep l P) (hq : WRep rt Q) (flag : Nat) :
    WRep (choosePoint r l rt flag) (if flag % 2 = 1 then Q else P) := by
  obtain ⟨jl, hjl, hpl⟩ := hl
  obtain ⟨jr, hjr, hpr⟩ := hq
  have c := choose_rep (fits_field hr) hjl hjr flag (flag % 2 == 1)
    (by rcases Nat.mod_two_eq_zero_or_one flag with h | h <;> simp [h])
  refine ⟨_, c, ?_⟩
  have := choose_represents jl jr P Q (flag % 2 == 1) hpl hpr
  rcases Nat.mod_two_eq_zero_or_one flag with h | h <;> simp_all

/-- `scalar_multiply` on the field ring: for a representation of a curve
point `P` and a big-endian octet scalar, a representation of
`(bytesValue scalar) • P`. No hypothesis on the group law is left. -/
theorem scalar_multiply_correct {r : Mont} (hr : montgomery PRIME = some r) {base : WPoint}
    {P : Point (Fin p)} (hP : OnCurve bP P) (hb : WRep base P) (scalar : List Nat)
    (octets : ∀ o ∈ scalar, o < 256) :
    WRep (scalarMultiply r base scalar) (nsmul addSpec none P (bytesValue scalar)) := by
  obtain ⟨j, hj, hp⟩ := hb
  exact ⟨_, scalarMultiply_rep (fits_field hr) hj scalar,
    scalar_multiply_correct_curve j P hP hp scalar octets⟩


/-! ### Fits versions of the point theorems -/

section fitsPoints
variable {r : Mont} (hf : Fits ringP r)
include hf

theorem wdouble {wp : WPoint} {P : Point (Fin p)} (h : WRep wp P) : WRep (doublePoint r wp) (addSpec P P) := by
  obtain ⟨j, hj, hp⟩ := h
  exact ⟨_, double_rep hf hj, double_represents_p j P hp⟩

theorem wadd {l rt : WPoint} {P Q : Point (Fin p)} (hl : WRep l P) (hq : WRep rt Q) :
    WRep (addPoints r l rt) (addSpec P Q) := by
  obtain ⟨jl, hjl, hpl⟩ := hl
  obtain ⟨jr, hjr, hpr⟩ := hq
  exact ⟨_, add_rep hf hjl hjr, add_represents_p jl jr P Q hpl hpr⟩

theorem wscalar {base : WPoint} {P : Point (Fin p)} (hP : OnCurve bP P) (hb : WRep base P)
    (scalar : List Nat) (octets : ∀ o ∈ scalar, o < 256) :
    WRep (scalarMultiply r base scalar) (nsmul addSpec none P (bytesValue scalar)) := by
  obtain ⟨j, hj, hp⟩ := hb
  exact ⟨_, scalarMultiply_rep hf hj scalar, scalar_multiply_correct_curve j P hP hp scalar octets⟩

end fitsPoints

/-! ### (b) `affine` -/

/-- The 32 big-endian octets of a field element: `I2OSP(a, 32)`. -/
def enc (a : Fin p) : List Nat := i2ospDigits a.val 32

theorem p_small : p ≤ 256 ^ 32 := by decide
theorem n_small : n ≤ 256 ^ 32 := by decide
theorem p_lt_two_n : p < 2 * n := one_reduction_suffices.2

theorem enc_spec (a : Fin p) : (enc a).length = 32 ∧ (∀ o ∈ enc a, o < 256) ∧
    bytesValue (enc a) = a.val ∧ i2osp a.val 32 = some (enc a) := by
  have lt : a.val < 256 ^ 32 := Nat.lt_of_lt_of_le a.isLt p_small
  refine ⟨i2ospDigits_length _ _, i2ospDigits_octets _ _, ?_, ?_⟩
  · rw [enc, bytesValue_i2ospDigits, Nat.mod_eq_of_lt lt]
  · unfold i2osp; rw [if_neg (by omega)]; rfl

theorem primeMinusTwo_value : bytesValue PRIME_MINUS_TWO + 2 = p := by decide +kernel
theorem orderMinusTwo_value : bytesValue ORDER_MINUS_TWO + 2 = n := by decide +kernel
theorem primeMinusTwo_octets : ∀ b ∈ PRIME_MINUS_TWO, b < 256 := by decide
theorem orderMinusTwo_octets : ∀ b ∈ ORDER_MINUS_TWO, b < 256 := by decide

theorem waffine {r : Mont} (hf : Fits ringP r) {wp : WPoint} {P : Point (Fin p)} (h : WRep wp P) :
    affine r wp = P.map (fun c => (enc c.1, enc c.2)) := by
  obtain ⟨j, ⟨hx, hy, hz⟩, hP⟩ := h
  unfold affine
  rw [res_zeroMask hqP hz]
  cases P with
  | none =>
    have z0 : j.z = 0 := hP
    rw [if_pos z0, if_pos rfl]; rfl
  | some c =>
    obtain ⟨x, y⟩ := c
    obtain ⟨zne, ex, ey⟩ := hP
    rw [if_neg zne, if_neg (by decide)]
    have inv := res_inv hf hqP hz PRIME_MINUS_TWO primeMinusTwo_octets primeMinusTwo_value
    have sq := res_mul hf hqP inv inv
    have X := res_mul hf hqP hx sq
    have Y := res_mul hf hqP hy (res_mul hf hqP sq inv)
    have zi : j.z * j.z⁻¹ = 1 := Field.mul_inv_cancel zne
    have ex' : j.x * (j.z⁻¹ * j.z⁻¹) = x := by rw [ex]; grind
    have ey' : j.y * (j.z⁻¹ * j.z⁻¹ * j.z⁻¹) = y := by rw [ey]; grind
    rw [ex'] at X
    rw [ey'] at Y
    simp only [P256PointsImpl.square]
    rw [res_toBytes hf hqP p_small X, res_toBytes hf hqP p_small Y]
    rfl

/-- `affine` on the field ring: the 32-octet big-endian encodings of the
affine coordinates, and `NONE` exactly at infinity. -/
theorem affine_correct {r : Mont} (hr : montgomery PRIME = some r) {wp : WPoint} {P : Point (Fin p)}
    (h : WRep wp P) : affine r wp = P.map (fun c => (enc c.1, enc c.2)) :=
  waffine (fits_field hr) h

/-! ### The domain -/

theorem rep_one (x y : Fin p) : Represents (⟨x, y, 1⟩ : Jacobian (Fin p)) (some (x, y)) :=
  ⟨show (1 : Fin p) ≠ 0 by decide +kernel, by grind, by grind⟩

def gX : Fin p := toF p (bytesValue BASE_X)
def gY : Fin p := toF p (bytesValue BASE_Y)
/-- The SEC 2 base point `G`. -/
def basePoint : Point (Fin p) := some (gX, gY)

theorem curve_iff (x y : Nat) :
    (toF p y * toF p y = toF p x * toF p x * toF p x - 3 * toF p x + bP) ↔
      (y ^ 2) % p = (x ^ 3 + (p - 3) * x + curveB) % p := by
  have e1 : toF p (y ^ 2) = toF p y * toF p y := by rw [Nat.pow_two, toF_mul]
  have e2 : toF p (x ^ 3 + (p - 3) * x + curveB) =
      toF p x * toF p x * toF p x + toF p (p - 3) * toF p x + bP := by
    rw [toF_add, toF_add, toF_mul, show x ^ 3 = x * x * x by rw [Nat.pow_succ, Nat.pow_two], toF_mul, toF_mul]
    rfl
  have h3 : toF p (p - 3) + 3 = 0 := by decide +kernel
  rw [← toF_eq_iff, e1, e2]
  constructor <;> intro h <;> grind

theorem basePoint_onCurve : OnCurve bP basePoint :=
  (curve_iff _ _).mpr (by decide +kernel)

structure DomainOK (d : Domain) : Prop where
  field : Fits ringP d.field
  order : Fits ringN d.order
  curveB : FR d.curveB bP
  base : WRep d.base basePoint

theorem curveB_value : bytesValue CURVE_B = curveB := by decide +kernel

/-- `p256_domain()` returns the rings of `P256Setup`, the residue of `b`
and a representation of `G`. -/
theorem p256Domain_ok : ∃ d, p256Domain = some d ∧ DomainOK d := by
  obtain ⟨rf, hrf, -⟩ := P256Setup.field_setup
  obtain ⟨ro, hro, -⟩ := P256Setup.order_setup
  have ff := fits_field hrf
  have fo := fits_order hro
  obtain ⟨iC, rC⟩ := res_fromBytes ff hqP CURVE_B (by decide)
  obtain ⟨iX, rX⟩ := res_fromBytes ff hqP BASE_X (by decide)
  obtain ⟨iY, rY⟩ := res_fromBytes ff hqP BASE_Y (by decide)
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (iC.mpr ⟨by decide, by decide +kernel⟩)
  obtain ⟨bx, hx⟩ := Option.isSome_iff_exists.mp (iX.mpr ⟨by decide, by decide +kernel⟩)
  obtain ⟨bY, hy⟩ := Option.isSome_iff_exists.mp (iY.mpr ⟨by decide, by decide +kernel⟩)
  refine ⟨⟨rf, ro, c, ⟨bx, bY, residueOne rf⟩⟩, ?_, ⟨ff, fo, ?_, ?_⟩⟩
  · unfold p256Domain; rw [hrf, hro]; simp only [hc, hx, hy]
  · have := rC c hc; rwa [curveB_value] at this
  · exact ⟨⟨gX, gY, 1⟩, ⟨rX bx hx, rY bY hy, res_one ff hqP⟩, rep_one gX gY⟩

theorem domain_ok {d : Domain} (hd : p256Domain = some d) : DomainOK d := by
  obtain ⟨d', h', ok⟩ := p256Domain_ok
  rw [hd] at h'; cases h'; exact ok

/-! ### (c) `public_key_point` -/

/-- The point an uncompressed SEC 1 encoding names. -/
def peerPoint (peer : List Nat) : Point (Fin p) :=
  some (toF p (bytesValue ((peer.drop 1).take 32)), toF p (bytesValue (peer.drop 33)))

theorem resCurve_iff (X Y : Fin p) :
    (Y * Y = X * (X * X) - ((X + X) + X) + bP) ↔ Y * Y = X * X * X - 3 * X + bP := by
  constructor <;> intro h <;> grind

theorem slice_eq (peer : List Nat) : DerImpl.slice peer 2 (P256_SCALAR_BYTES + 1) = (peer.drop 1).take 32 := rfl

theorem right_eq {peer : List Nat} (l : peer.length = 65) : DerImpl.right peer P256_SCALAR_BYTES = peer.drop 33 := by
  show peer.drop (peer.length - 32) = _; rw [l]

theorem prefix_ok {peer : List Nat} (l : peer.length = 65) (h4 : peer.headD 0 = 4) :
    ¬(peer.length ≠ SEC1_BYTES ∨ peer.headD 0 ≠ UNCOMPRESSED) := by
  show ¬(peer.length ≠ 65 ∨ peer.headD 0 ≠ 4); omega

theorem publicKeyPoint_eq {d : Domain} (ok : DomainOK d) {peer : List Nat} (l : peer.length = 65)
    (h4 : peer.headD 0 = 4) {cx cy : List Nat} {X Y : Fin p}
    (hx : fromBytes d.field ((peer.drop 1).take 32) = some cx) (hy : fromBytes d.field (peer.drop 33) = some cy)
    (rx : FR cx X) (ry : FR cy Y) :
    publicKeyPoint d peer =
      if Y * Y = X * X * X - 3 * X + bP then some ⟨cx, cy, residueOne d.field⟩ else none := by
  have F := ok.field
  have sqY := res_mul F hqP ry ry
  have onc := res_add F hqP (res_sub F hqP (res_mul F hqP rx (res_mul F hqP rx rx))
    (res_add F hqP (res_add F hqP rx rx) rx)) ok.curveB
  have eqv := res_eq hqP sqY onc
  unfold publicKeyPoint
  rw [if_neg (prefix_ok l h4), slice_eq, right_eq l, hx, hy]
  dsimp only
  split
  · rename_i ne
    rw [if_neg]
    intro c; exact ne (eqv.mpr ((resCurve_iff X Y).mpr c))
  · rename_i e
    rw [if_pos]
    exact (resCurve_iff X Y).mp (eqv.mp (Classical.not_not.mp e))

theorem take_drop_octets {peer : List Nat} (h : ∀ o ∈ peer, o < 256) :
    (∀ o ∈ (peer.drop 1).take 32, o < 256) ∧ (∀ o ∈ peer.drop 33, o < 256) :=
  ⟨fun o ho => h o (List.mem_of_mem_drop (List.mem_of_mem_take ho)), fun o ho => h o (List.mem_of_mem_drop ho)⟩

/-- `public_key_point` accepts exactly `P256Protocol.publicKey` (65 octets,
prefix 4, both coordinates below `p`, on the curve), and returns a
representation of the decoded point, which is on the curve. -/
theorem public_key_point_correct {d : Domain} (hd : p256Domain = some d) (peer : List Nat)
    (octets : ∀ o ∈ peer, o < 256) :
    (publicKeyPoint d peer).isSome = publicKey peer ∧
      ∀ wp, publicKeyPoint d peer = some wp → WRep wp (peerPoint peer) ∧ OnCurve bP (peerPoint peer) := by
  have ok := domain_ok hd
  have iff := publicKey_iff peer
  by_cases pre : peer.length = 65 ∧ peer.headD 0 = 4
  · obtain ⟨l, h4⟩ := pre
    obtain ⟨o1, o2⟩ := take_drop_octets octets
    obtain ⟨ixs, rxs⟩ := res_fromBytes ok.field hqP _ o1
    obtain ⟨iys, rys⟩ := res_fromBytes ok.field hqP _ o2
    have len1 : ((peer.drop 1).take 32).length ≤ 32 := by simp [l]
    have len2 : (peer.drop 33).length ≤ 32 := by simp [l]
    have rejected : publicKeyPoint d peer = none → publicKey peer = false →
        (publicKeyPoint d peer).isSome = publicKey peer ∧
          ∀ wp, publicKeyPoint d peer = some wp → WRep wp (peerPoint peer) ∧ OnCurve bP (peerPoint peer) := by
      intro e pk; rw [e, pk]; exact ⟨rfl, fun wp h => by cases h⟩
    cases hx : fromBytes d.field ((peer.drop 1).take 32) with
    | none =>
      apply rejected
      · unfold publicKeyPoint; rw [if_neg (prefix_ok l h4), slice_eq, hx]
      · cases h : publicKey peer
        · rfl
        · have := ixs.mpr ⟨len1, (iff.mp h).2.2.1⟩; rw [hx] at this; cases this
    | some cx =>
    cases hy : fromBytes d.field (peer.drop 33) with
    | none =>
      apply rejected
      · unfold publicKeyPoint; rw [if_neg (prefix_ok l h4), slice_eq, right_eq l, hx, hy]
      · cases h : publicKey peer
        · rfl
        · have := iys.mpr ⟨len2, (iff.mp h).2.2.2.1⟩; rw [hy] at this; cases this
    | some cy =>
      have X := rxs cx hx
      have Y := rys cy hy
      have xl : bytesValue ((peer.drop 1).take 32) < p := (ixs.mp (by rw [hx]; rfl)).2
      have yl : bytesValue (peer.drop 33) < p := (iys.mp (by rw [hy]; rfl)).2
      rw [publicKeyPoint_eq ok l h4 hx hy X Y]
      by_cases c : toF p (bytesValue (peer.drop 33)) * toF p (bytesValue (peer.drop 33)) =
          toF p (bytesValue ((peer.drop 1).take 32)) * toF p (bytesValue ((peer.drop 1).take 32)) *
            toF p (bytesValue ((peer.drop 1).take 32)) - 3 * toF p (bytesValue ((peer.drop 1).take 32)) + bP
      · rw [if_pos c]
        have pk : publicKey peer = true := iff.mpr ⟨l, h4, xl, yl, (curve_iff _ _).mp c⟩
        refine ⟨by rw [pk]; rfl, fun wp hw => ?_⟩
        cases hw
        exact ⟨⟨⟨_, _, 1⟩, ⟨X, Y, res_one ok.field hqP⟩, rep_one _ _⟩, c⟩
      · rw [if_neg c]
        have pk : publicKey peer = false := by
          cases h : publicKey peer
          · rfl
          · exact absurd ((curve_iff _ _).mpr (iff.mp h).2.2.2.2) c
        rw [pk]
        exact ⟨rfl, fun wp h => by cases h⟩
  · have none : publicKeyPoint d peer = none := by
      unfold publicKeyPoint
      rw [if_pos (by show peer.length ≠ 65 ∨ peer.headD 0 ≠ 4; omega)]
    have pk : publicKey peer = false := by
      cases h : publicKey peer
      · rfl
      · obtain ⟨l, h4, _⟩ := iff.mp h; exact absurd ⟨l, h4⟩ pre
    rw [none, pk]
    exact ⟨rfl, fun wp h => by cases h⟩

/-! ### (d) `verify_ecdsa_sha256` -/

/-- The concrete group of `verifySpec`: `k·P` is `nsmul addSpec none P k`,
the sum is `addSpec`, the identity is `none`, and the x-coordinate is the
value of the affine `x` (`0` at infinity, never consulted there). -/
def curveGroup : Group (Point (Fin p)) where
  smul k P := nsmul addSpec none P k
  add := addSpec
  infinity := none
  xCoordinate P := match P with
    | none => 0
    | some (x, _) => x.val

/-- The inverse of `s` modulo `n`, in the field `Z/nZ`. -/
def invN (s : Nat) : Nat := ((toF n s)⁻¹ : Fin n).val

theorem invN_spec (s : Nat) (hs : s % n ≠ 0) : s * invN s % n = 1 := by
  have ne : toF n s ≠ 0 := by
    intro h; apply hs; have := congrArg Fin.val h; rw [toF_val_eq] at this; exact this
  have e : toF n (s * invN s) = 1 := by
    rw [toF_mul, invN, toF_val]; exact Field.mul_inv_cancel ne
  have := congrArg Fin.val e
  rw [toF_val_eq] at this
  exact this

theorem verifySpec_eq (b q : Point (Fin p)) (e r s w : Nat) (h : 1 ≤ r ∧ r < n ∧ 1 ≤ s ∧ s < n) :
    verifySpec curveGroup b q e r s w =
      (match addSpec (nsmul addSpec none b (e * w % n)) (nsmul addSpec none q (r * w % n)) with
        | none => false
        | some (x, _) => x.val % n == r) := by
  unfold verifySpec; rw [if_pos h]
  simp only [curveGroup]
  split <;> simp_all

theorem verifySpec_out (b q : Point (Fin p)) (e r s w : Nat) (h : ¬(1 ≤ r ∧ r < n ∧ 1 ≤ s ∧ s < n)) :
    verifySpec curveGroup b q e r s w = false := by
  unfold verifySpec; rw [if_neg h]

theorem mul_inv_val (a s : Nat) :
    (toF n a * (toF n s)⁻¹).val = a % n * invN s % n := by
  rw [show (toF n s)⁻¹ = toF n (invN s) from (toF_val n _).symm, ← toF_mul, toF_val_eq]
  exact (Nat.mod_mul_mod _ _ _).symm

theorem scalar_value (a : Fin n) : bytesValue (i2ospDigits a.val 32) = a.val := by
  rw [bytesValue_i2ospDigits, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le a.isLt n_small)]

theorem order_fromBytes {d : Domain} (ok : DomainOK d) (v : Nat) :
    ((fromBytes d.order (DerSpec.minimalOctets v)).isSome ↔ v < n) ∧
      ∀ w, fromBytes d.order (DerSpec.minimalOctets v) = some w → Res ringN w (toF n v) := by
  obtain ⟨i, rp⟩ := res_fromBytes ok.order hqN (DerSpec.minimalOctets v) (DerProof.minimalOctets_octets v)
  rw [DerProof.minimalOctets_value] at i rp
  refine ⟨i.trans ⟨fun h => h.2, fun h => ⟨DerProof.minimalOctets_length v 32 (by decide)
    (Nat.lt_of_lt_of_le h n_small), h⟩⟩, rp⟩

theorem zero_flag {w : List Nat} {v : Nat} (hv : v < n) (h : Res ringN w (toF n v)) :
    (zeroMask w = 1) ↔ v = 0 := by
  rw [res_zeroMask hqN h]
  have : toF n v = 0 ↔ v = 0 := by
    constructor
    · intro e; have := congrArg Fin.val e; rw [toF_val_eq, Nat.mod_eq_of_lt hv] at this; exact this
    · intro e; subst e; rfl
  by_cases z : toF n v = 0
  · rw [if_pos z]; exact ⟨fun _ => this.mp z, fun _ => rfl⟩
  · rw [if_neg z]; exact ⟨fun h => absurd h (by decide), fun e => absurd (this.mpr e) z⟩

theorem sha256_facts (message : List Nat) (hm : ∀ o ∈ message, o < 256) :
    P256PointsImpl.sha256 message = Sha256Spec.sha256 message ∧
      (Sha256Spec.sha256 message).length = 32 ∧ (∀ o ∈ Sha256Spec.sha256 message, o < 256) := by
  refine ⟨Sha256Impl.sha256Bytes_eq message hm, HmacImpl.sha256_length message, ?_⟩
  intro o ho
  simp only [Sha256Spec.sha256, List.mem_flatMap, Sha256Spec.wordOctets, List.mem_map] at ho
  obtain ⟨_, _, _, _, rfl⟩ := ho
  exact Nat.mod_lt _ (by decide)

/-- `verify_ecdsa_sha256(peer, message, signature)` on the built domain is
FIPS 186-5 §6.4.2 for SHA-256: the key is a valid uncompressed SEC 1
point, the signature is the DER `SEQUENCE { INTEGER r, INTEGER s }`, and
`verifySpec` holds for `e = SHA-256(message) mod n` in the concrete curve
group, with `w` the inverse of `s` modulo `n`. -/
theorem verifyEcdsa_correct (peer message signature : List Nat)
    (hp : ∀ o ∈ peer, o < 256) (hm : ∀ o ∈ message, o < 256) (hs : ∀ o ∈ signature, o < 256)
    (fits : signature.length ≤ DerImpl.MAX_LENGTH) :
    verifyEcdsa peer message signature = true ↔
      publicKey peer = true ∧ ∃ r s, signature = DerSpec.seqOfTwoIntegers r s ∧
        verifySpec curveGroup basePoint (peerPoint peer)
          (bytesValue (Sha256Spec.sha256 message) % n) r s (invN s) = true := by
  obtain ⟨d, hd, ok⟩ := p256Domain_ok
  have pkc := public_key_point_correct hd peer hp
  have dps := DerProof.ecdsaSignature_spec signature hs fits
  unfold verifyEcdsa; rw [hd]; dsimp only
  unfold verifyEcdsaWith
  cases hpk : publicKeyPoint d peer with
  | none =>
    have : publicKey peer = false := by rw [← pkc.1, hpk]; rfl
    simp [this]
  | some signer =>
  obtain ⟨hQ, hQc⟩ := pkc.2 signer hpk
  have pkt : publicKey peer = true := by rw [← pkc.1, hpk]; rfl
  cases hder : DerImpl.derPair signature with
  | none =>
    have := dps.1.mp hder
    simp only [Bool.false_eq_true, false_iff, _root_.not_and, _root_.not_exists]
    intro _ r s h; exact absurd h (this r s)
  | some RS =>
  obtain ⟨R, S⟩ := RS
  obtain ⟨r, s, hsig, hR, hS, -, -, -, -, -, -⟩ := dps.2.2 R S hder
  have rhs : (publicKey peer = true ∧ ∃ r' s', signature = DerSpec.seqOfTwoIntegers r' s' ∧
      verifySpec curveGroup basePoint (peerPoint peer)
        (bytesValue (Sha256Spec.sha256 message) % n) r' s' (invN s') = true) ↔
      verifySpec curveGroup basePoint (peerPoint peer)
        (bytesValue (Sha256Spec.sha256 message) % n) r s (invN s) = true := by
    constructor
    · rintro ⟨-, r', s', h', v⟩
      have e := dps.2.1 r' s' h'
      rw [hder, hR, hS] at e
      simp only [Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨e1, e2⟩ := e
      have er : r = r' := by rw [← DerProof.minimalOctets_value r, e1, DerProof.minimalOctets_value]
      have es : s = s' := by rw [← DerProof.minimalOctets_value s, e2, DerProof.minimalOctets_value]
      subst er es; exact v
    · intro v; exact ⟨pkt, r, s, hsig, v⟩
  rw [rhs]
  subst hR hS
  try dsimp only
  obtain ⟨iR, rR⟩ := order_fromBytes ok r
  obtain ⟨iS, rS⟩ := order_fromBytes ok s
  cases hcr : fromBytes d.order (DerSpec.minimalOctets r) with
  | none =>
    have : ¬ r < n := fun h => by have := iR.mpr h; rw [hcr] at this; cases this
    rw [verifySpec_out _ _ _ _ _ _ (by omega)]
  | some cR =>
  cases hcs : fromBytes d.order (DerSpec.minimalOctets s) with
  | none =>
    have : ¬ s < n := fun h => by have := iS.mpr h; rw [hcs] at this; cases this
    rw [verifySpec_out _ _ _ _ _ _ (by omega)]
  | some cS =>
  have rl : r < n := iR.mp (by rw [hcr]; rfl)
  have sl : s < n := iS.mp (by rw [hcs]; rfl)
  have RR := rR cR hcr
  have RS := rS cS hcs
  try dsimp only
  by_cases z : zeroMask cR = 1 ∨ zeroMask cS = 1
  · rw [if_pos z]
    rw [zero_flag rl RR, zero_flag sl RS] at z
    rw [verifySpec_out _ _ _ _ _ _ (by omega)]
  rw [if_neg z]
  rw [zero_flag rl RR, zero_flag sl RS] at z
  rw [verifySpec_eq _ _ _ _ _ _ (by omega)]
  obtain ⟨hsha, hlen, hoct⟩ := sha256_facts message hm
  have hsmall : bytesValue (Sha256Spec.sha256 message) < 2 * n := by
    have := bytesValue_lt _ hoct
    rw [hlen] at this
    exact Nat.lt_trans (by simpa using this) one_reduction_suffices.1
  obtain ⟨dg, hdg, RD⟩ := res_fromBytesReduced ok.order hqN _ hoct (by omega) hsmall n_small
  try dsimp only
  rw [hsha, hdg]
  try dsimp only
  have inv := res_inv ok.order hqN RS ORDER_MINUS_TWO orderMinusTwo_octets orderMinusTwo_value
  have U1 := res_mul ok.order hqN RD inv
  have U2 := res_mul ok.order hqN RR inv
  rw [res_toBytes ok.order hqN n_small U1, res_toBytes ok.order hqN n_small U2]
  try dsimp only
  have first := wscalar ok.field basePoint_onCurve ok.base _ (i2ospDigits_octets
    (toF n (bytesValue (Sha256Spec.sha256 message)) * (toF n s)⁻¹).val 32)
  have second := wscalar ok.field hQc hQ _ (i2ospDigits_octets (toF n r * (toF n s)⁻¹).val 32)
  have sum := wadd ok.field first second
  rw [waffine ok.field sum, scalar_value, scalar_value, mul_inv_val, mul_inv_val,
    Nat.mod_eq_of_lt rl]
  cases hpt : addSpec (nsmul addSpec none basePoint (bytesValue (Sha256Spec.sha256 message) % n * invN s % n))
      (nsmul addSpec none (peerPoint peer) (r * invN s % n)) with
  | none => rfl
  | some xy =>
  obtain ⟨x, y⟩ := xy
  dsimp only [Option.map]
  obtain ⟨-, eo, ev, -⟩ := enc_spec x
  obtain ⟨c, hc, RC⟩ := res_fromBytesReduced ok.order hqN (enc x) eo (by rw [(enc_spec x).1]; exact Nat.le_refl _)
    (by rw [ev]; exact Nat.lt_trans x.isLt p_lt_two_n) n_small
  rw [hc]
  try dsimp only
  have e := res_eq hqN RC RR
  rw [ev, toF_eq_iff, Nat.mod_eq_of_lt rl] at e
  rw [beq_iff_eq, beq_iff_eq, e]

end NetCrypto.P256PointsProof
