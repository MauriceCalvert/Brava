import NetCrypto.DerProof
import NetCrypto.Pkcs8Spec
/-!
`read_pkcs8` (model `Pkcs8Impl`) against the profile (`Pkcs8Spec`).

Completeness: `ed25519_complete` and `p256_complete` (every key of the
profile, every choice of the optional `[0]` parameters and `[1]` public key):
`read_pkcs8` returns the key material from its DER encoding. The generic
lemmas (`childrenLoop_complete`, `read_seg`, `boundedChildren_chain`) serve
`Pkcs8Sound` too, which proves the converse and states
`readPkcs8_ok_iff`: `read_pkcs8` returns `Ok(m)` exactly when the input is
the DER encoding of a PKCS#8 key of the profile carrying `m`
(`Pkcs8Spec.Accepted`), and nothing else (no BER, no trailing data, no
attributes, no other version).
-/
namespace NetCrypto.Pkcs8Proof
open NetCrypto.DerSpec NetCrypto.DerImpl NetCrypto.DerProof NetCrypto.Pkcs8Impl NetCrypto.Pkcs8Spec

/-! ### Consecutive TLVs -/

def tlvs : List (Nat × List Nat) → List Nat
  | [] => []
  | p :: rest => tlv p.1 p.2 ++ tlvs rest

/-- A TLV `read_item` reads in one identifier octet. -/
def LowTlv (p : Nat × List Nat) : Prop :=
  p.1 &&& LOW_TAG_MASK ≠ HIGH_TAG_FORM ∧ ¬ (readTagClass p.1 = .universalTag ∧ p.1 &&& LOW_TAG_MASK = EOC_TAG) ∧
    p.2.length < 2 ^ 32

/-- `m` is the item of the TLV `tlv i c` placed in `bytes`. -/
def Placed (bytes : List Nat) (m : DerItem) (i : Nat) (c : List Nat) : Prop :=
  ∃ pre post, bytes = pre ++ tlv i c ++ post ∧
    m = ⟨readTagClass i, i &&& LOW_TAG_MASK, constructedOf i, pre.length + 1,
      pre.length + 1 + 1 + (derLength c.length).length, pre.length + 1 + 1 + (derLength c.length).length + c.length⟩

/-- Items and TLVs, pairwise placed. -/
inductive AllPlaced (bytes : List Nat) : List DerItem → List (Nat × List Nat) → Prop
  | nil : AllPlaced bytes [] []
  | cons {m : DerItem} {p : Nat × List Nat} {ms : List DerItem} {ps : List (Nat × List Nat)} :
      Placed bytes m p.1 p.2 → AllPlaced bytes ms ps → AllPlaced bytes (m :: ms) (p :: ps)

theorem childrenLoop_complete (ps : List (Nat × List Nat)) : ∀ (pre post : List Nat) (items : List DerItem)
    (parent : DerItem) (limit : Nat),
    parent.after = pre.length + 1 + (tlvs ps).length →
    items.length + ps.length ≤ limit →
    (pre ++ tlvs ps ++ post).length ≤ MAX_LENGTH →
    (∀ p ∈ ps, LowTlv p) →
    ∃ new, childrenLoop (pre ++ tlvs ps ++ post) parent limit (pre.length + 1) items = some (items ++ new) ∧
      AllPlaced (pre ++ tlvs ps ++ post) new ps := by
  induction ps with
  | nil =>
    intro pre post items parent limit ha _ _ _
    refine ⟨[], ?_, AllPlaced.nil⟩
    rw [childrenLoop_unfold, if_neg (by simp [tlvs] at ha; omega)]
    simp
  | cons p rest ih =>
    intro pre post items parent limit ha hl hfit hlow
    obtain ⟨i, c⟩ := p
    obtain ⟨hid, heoc, hc⟩ := hlow (i, c) (by simp)
    have htl := tlv_length i c
    have hlen : (tlvs ((i, c) :: rest)).length = (tlv i c).length + (tlvs rest).length := by simp [tlvs]
    have hb : pre ++ tlvs ((i, c) :: rest) ++ post = pre ++ (i :: derLength c.length ++ c) ++ (tlvs rest ++ post) := by
      simp [tlvs, tlv]
    have hb2 : pre ++ tlvs ((i, c) :: rest) ++ post = (pre ++ tlv i c) ++ tlvs rest ++ post := by
      simp [tlvs]
    have hr := readItem_complete pre (tlvs rest ++ post) c i (pre.length + 1) parent.after rfl
      (by rw [ha, hlen, htl]; omega) (by rw [← hb, ha]; simp only [List.length_append] at hfit ⊢; omega)
      (by rw [← hb]; exact hfit) hid heoc hc
    rw [← hb] at hr
    have hpos : pre.length + 1 < parent.after := by rw [ha, hlen, htl]; omega
    have hnext : pre.length + 1 + 1 + (derLength c.length).length + c.length = (pre ++ tlv i c).length + 1 := by
      simp only [List.length_append, htl]; omega
    obtain ⟨new, hnew, hall⟩ := ih (pre ++ tlv i c) post
      (items ++ [⟨readTagClass i, i &&& LOW_TAG_MASK, constructedOf i, pre.length + 1,
        pre.length + 1 + 1 + (derLength c.length).length, pre.length + 1 + 1 + (derLength c.length).length + c.length⟩])
      parent limit (by rw [ha, hlen]; simp only [List.length_append]; omega)
      (by simp only [List.length_append, List.length_cons, List.length_nil] at hl ⊢; omega)
      (by rw [← hb2]; exact hfit) (fun q hq => hlow q (by simp [hq]))
    refine ⟨⟨readTagClass i, i &&& LOW_TAG_MASK, constructedOf i, pre.length + 1,
        pre.length + 1 + 1 + (derLength c.length).length,
        pre.length + 1 + 1 + (derLength c.length).length + c.length⟩ :: new, ?_, ?_⟩
    · rw [childrenLoop_unfold, if_pos hpos, if_neg (by simp only [List.length_cons] at hl; omega), hr]
      dsimp only
      rw [← hnext] at hnew
      rw [hb2, hnew]
      simp
    · refine AllPlaced.cons ⟨pre, tlvs rest ++ post, by simp [tlvs], rfl⟩ ?_
      rw [hb2]; exact hall

theorem placed_valueBytes (bytes : List Nat) (m : DerItem) (i : Nat) (c : List Nat) (h : Placed bytes m i c) :
    valueBytes bytes m = some c := by
  obtain ⟨pre, post, rfl, rfl⟩ := h
  have := valueBytes_pre (pre ++ [i] ++ derLength c.length) c post
    ⟨readTagClass i, i &&& LOW_TAG_MASK, constructedOf i, pre.length + 1,
      pre.length + 1 + 1 + (derLength c.length).length, pre.length + 1 + 1 + (derLength c.length).length + c.length⟩
    (by simp; omega) (by simp; omega)
  rw [show pre ++ [i] ++ derLength c.length ++ c ++ post = pre ++ tlv i c ++ post by simp [tlv]] at this
  exact this

theorem placed_children (bytes : List Nat) (m : DerItem) (i : Nat) (qs : List (Nat × List Nat)) (limit : Nat)
    (h : Placed bytes m i (tlvs qs)) (hcons : constructedOf i = true) (hlow : ∀ q ∈ qs, LowTlv q)
    (hlim : qs.length ≤ limit) (fits : bytes.length ≤ MAX_LENGTH) :
    ∃ new, boundedChildren bytes m limit = some new ∧ AllPlaced bytes new qs := by
  obtain ⟨pre, post, hbytes, hm⟩ := h
  have hb : bytes = (pre ++ i :: derLength (tlvs qs).length) ++ tlvs qs ++ post := by rw [hbytes]; simp [tlv]
  obtain ⟨new, hnew, hall⟩ := childrenLoop_complete qs (pre ++ i :: derLength (tlvs qs).length) post [] m limit
    (by rw [hm]; simp; omega) (by simp; omega) (by rw [← hb]; exact fits) hlow
  refine ⟨new, ?_, by rw [hb]; exact hall⟩
  unfold boundedChildren
  rw [if_neg (by rw [hm, hbytes]; simp [hcons, tlv]; omega)]
  rw [show m.content = (pre ++ i :: derLength (tlvs qs).length).length + 1 by rw [hm]; simp; omega, hb, hnew]
  simp

theorem readDer_complete (i : Nat) (c : List Nat) (hlow : LowTlv (i, c)) (fits : (tlv i c).length ≤ MAX_LENGTH) :
    ∃ m, readDer (tlv i c) = some m ∧ Placed (tlv i c) m i c := by
  obtain ⟨hid, heoc, hc⟩ := hlow
  have htl := tlv_length i c
  have hr := readItem_complete [] [] c i 1 ((tlv i c).length + 1) rfl (by rw [htl]; simp; omega)
    (by simp [tlv]) (by simpa [tlv] using fits) hid heoc hc
  rw [show [] ++ (i :: derLength c.length ++ c) ++ [] = tlv i c by simp [tlv]] at hr
  refine ⟨_, ?_, ⟨[], [], by simp, rfl⟩⟩
  simp only [readDer]
  rw [hr]
  dsimp only
  rw [if_pos (by rw [htl]; omega)]
  simp

/-! ### Small facts -/

theorem id_ec : ID_EC_PUBLIC_KEY = OID_EC_PUBLIC_KEY := rfl
theorem id_p256 : ID_SECP256R1 = OID_SECP256R1 := rfl
theorem id_ed : ID_ED25519 = OID_ED25519 := rfl

theorem allPlaced_one {b : List Nat} {ms : List DerItem} {p : Nat × List Nat} (h : AllPlaced b ms [p]) :
    ∃ m1, ms = [m1] ∧ Placed b m1 p.1 p.2 := by
  rcases h with _ | ⟨h1, _ | _⟩; exact ⟨_, rfl, h1⟩

theorem allPlaced_two {b : List Nat} {ms : List DerItem} {p q : Nat × List Nat} (h : AllPlaced b ms [p, q]) :
    ∃ m1 m2, ms = [m1, m2] ∧ Placed b m1 p.1 p.2 ∧ Placed b m2 q.1 q.2 := by
  rcases h with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩; exact ⟨_, _, rfl, h1, h2⟩

theorem allPlaced_three {b : List Nat} {ms : List DerItem} {p q r : Nat × List Nat} (h : AllPlaced b ms [p, q, r]) :
    ∃ m1 m2 m3, ms = [m1, m2, m3] ∧ Placed b m1 p.1 p.2 ∧ Placed b m2 q.1 q.2 ∧ Placed b m3 r.1 r.2 := by
  rcases h with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | _⟩⟩⟩; exact ⟨_, _, _, rfl, h1, h2, h3⟩

theorem allPlaced_four {b : List Nat} {ms : List DerItem} {p q r t : Nat × List Nat}
    (h : AllPlaced b ms [p, q, r, t]) :
    ∃ m1 m2 m3 m4, ms = [m1, m2, m3, m4] ∧ Placed b m1 p.1 p.2 ∧ Placed b m2 q.1 q.2 ∧ Placed b m3 r.1 r.2 ∧
      Placed b m4 t.1 t.2 := by
  rcases h with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, _ | _⟩⟩⟩⟩; exact ⟨_, _, _, _, rfl, h1, h2, h3, h4⟩

theorem derLength_lt (L : Nat) (h : L < 128) : derLength L = [L] := by simp [derLength, h]

theorem derLength_one (L : Nat) (h1 : 128 ≤ L) (h2 : L < 256) : derLength L = [129, L] := by
  unfold derLength
  rw [if_neg (by omega), natOctets_pos L (by omega), show L / 256 = 0 by omega, natOctets_zero]
  simp [Nat.mod_eq_of_lt h2]

theorem placed_fields {bytes : List Nat} {m : DerItem} {i : Nat} {c : List Nat} (h : Placed bytes m i c) :
    m.kind = readTagClass i ∧ m.tag = i &&& LOW_TAG_MASK ∧ m.constructed = constructedOf i := by
  obtain ⟨_, _, _, rfl⟩ := h; exact ⟨rfl, rfl, rfl⟩

theorem placed_universal {bytes : List Nat} {m : DerItem} {i : Nat} {c : List Nat} (h : Placed bytes m i c)
    (t : Nat) (b : Bool) :
    universal m t b = (decide (readTagClass i = .universalTag) && decide (i &&& LOW_TAG_MASK = t) &&
      decide (constructedOf i = b)) := by
  obtain ⟨hk, ht, hc⟩ := placed_fields h
  simp [universal, hk, ht, hc]

theorem low_of (i : Nat) (c : List Nat) (hi : i < 256) (h1 : i &&& LOW_TAG_MASK ≠ HIGH_TAG_FORM)
    (h2 : ¬ (readTagClass i = .universalTag ∧ i &&& LOW_TAG_MASK = EOC_TAG)) (hc : c.length < 2 ^ 32) :
    LowTlv (i, c) := ⟨h1, h2, hc⟩

theorem placed_integer (bytes : List Nat) (m : DerItem) (v : Nat) (hv : v < 128) (h : Placed bytes m 2 [v]) :
    integerOctets bytes m = some [v] := by
  unfold integerOctets
  rw [placed_universal h, placed_valueBytes _ _ _ _ h]
  simp; decide

theorem placed_oid (bytes : List Nat) (m : DerItem) (oid : List Nat) (h : Placed bytes m 6 oid)
    (ho : oid.length ≠ 0 ∧ oid.foldl oidStep (some true) = some true) : objectIdentifier bytes m = some oid := by
  unfold objectIdentifier
  rw [placed_universal h, placed_valueBytes _ _ _ _ h]
  simp only [if_neg ho.1, ho.2]
  simp; decide

theorem oid_ec : OID_EC_PUBLIC_KEY.length ≠ 0 ∧ OID_EC_PUBLIC_KEY.foldl oidStep (some true) = some true := by decide
theorem oid_p256 : OID_SECP256R1.length ≠ 0 ∧ OID_SECP256R1.foldl oidStep (some true) = some true := by decide
theorem oid_ed : OID_ED25519.length ≠ 0 ∧ OID_ED25519.foldl oidStep (some true) = some true := by decide

theorem placed_curve (bytes : List Nat) (m : DerItem) (h : Placed bytes m 6 OID_SECP256R1) :
    namedCurve bytes m = some OID_SECP256R1 := by
  unfold namedCurve
  rw [placed_universal h]
  simp only [show (decide (readTagClass 6 = DerClass.universalTag) && decide (6 &&& LOW_TAG_MASK = TAG_OID) &&
    decide (constructedOf 6 = false)) = true by decide]
  exact placed_oid bytes m _ h oid_p256

theorem placed_bits (bytes : List Nat) (m : DerItem) (point : List Nat) (hp : point ≠ [])
    (h : Placed bytes m 3 (0 :: point)) : bitString bytes m = some ⟨point, 0⟩ := by
  unfold bitString
  rw [placed_universal h, placed_valueBytes _ _ _ _ h]
  have hl : 0 < point.length := List.length_pos_iff.mpr hp
  obtain ⟨last, hlast⟩ : ∃ last, getAt point point.length = some last := by
    unfold getAt; rw [if_pos (by omega)]; exact ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hr : right (0 :: point) ((0 :: point).length - 1) = point := by simp [right]
  simp only [show (decide (readTagClass 3 = DerClass.universalTag) && decide (3 &&& LOW_TAG_MASK = TAG_BIT_STRING) &&
    decide (constructedOf 3 = false)) = true by decide, Bool.not_true, Bool.false_eq_true, if_false, getAt_one]
  simp only [show ¬ (UNUSED_LAST < 0) by decide, if_false, hr, if_neg (by omega : ¬ point.length = 0), hlast]
  simp [lastMask]

/-! ### Completeness -/

theorem fits_of (l : List Nat) (h : l.length ≤ 4096) : l.length ≤ MAX_LENGTH := by unfold MAX_LENGTH; omega

theorem ed25519Key_complete (s : List Nat) (hs : s.length = 32) : ed25519Key (tlv 4 s) = .ok ⟨.ed25519, s, none⟩ := by
  have hlen : (tlv 4 s).length = 34 := by simp [tlv, hs, derLength_lt]
  obtain ⟨inner, hi, pi⟩ := readDer_complete 4 s (low_of 4 s (by decide) (by decide) (by decide) (by omega))
    (fits_of _ (by omega))
  unfold ed25519Key
  rw [hi]; dsimp only
  rw [placed_universal pi, placed_valueBytes _ _ _ _ pi]
  simp [hs, PRIVATE_KEY_OCTETS]
  decide

theorem ed25519_complete (s : List Nat) (hs : s.length = 32) :
    readPkcs8 (ed25519Encoding s) = .ok ⟨.ed25519, s, none⟩ := by
  have e : ed25519Encoding s = tlv 48 (tlvs [(2, [0]), (48, tlvs [(6, OID_ED25519)]), (4, tlv 4 s)]) := by
    simp [ed25519Encoding, edAlgorithm, tlvs, id_ed]
  have hl4 : (tlv 4 s).length = 34 := by simp [tlv_length, hs, derLength_lt]
  have hlen : (tlvs [(2, [0]), (48, tlvs [(6, OID_ED25519)]), (4, tlv 4 s)]).length = 46 := by
    simp [tlvs, tlv_length, hl4, derLength_lt, OID_ED25519]
  have fits : (ed25519Encoding s).length ≤ MAX_LENGTH := by
    apply fits_of; rw [e]; simp [tlv_length, hlen, derLength_lt]
  rw [e] at fits ⊢
  obtain ⟨root, hr, pr⟩ := readDer_complete 48 _ (low_of _ _ (by decide) (by decide) (by decide) (by omega)) fits
  obtain ⟨fields, hf, hall⟩ := placed_children _ root 48 _ MAX_KEY_FIELDS pr (by decide)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact low_of _ _ (by decide) (by decide) (by decide) (by decide)
      · exact low_of _ _ (by decide) (by decide) (by decide) (by simp [tlvs, tlv_length, derLength_lt, OID_ED25519])
      · exact low_of _ _ (by decide) (by decide) (by decide) (by omega))
    (by simp [MAX_KEY_FIELDS]) fits
  obtain ⟨f1, f2, f3, rfl, p1, p2, p3⟩ := allPlaced_three hall
  obtain ⟨parts, hp, hallp⟩ := placed_children _ _ 48 [(6, OID_ED25519)] ALGORITHM_FIELDS p2 (by decide)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq; exact low_of _ _ (by decide) (by decide) (by decide) (by decide))
    (by simp [ALGORITHM_FIELDS]) fits
  obtain ⟨a1, rfl, o1⟩ := allPlaced_one hallp
  have hoid := placed_oid _ _ _ o1 oid_ed
  have halg : keyAlgorithm (tlv 48 (tlvs [(2, [0]), (48, tlvs [(6, OID_ED25519)]), (4, tlv 4 s)])) f2 = some .ed25519 := by
    unfold keyAlgorithm
    rw [placed_universal p2, hp]
    simp [hoid]
    decide
  unfold readPkcs8
  rw [hr]; dsimp only
  rw [placed_universal pr, hf]
  simp only [show (decide (readTagClass 48 = DerClass.universalTag) && decide (48 &&& LOW_TAG_MASK = TAG_SEQUENCE) &&
    decide (constructedOf 48 = true)) = true by decide]
  have hc4 : (readTagClass 4 = .universalTag ∧ 4 &&& LOW_TAG_MASK = TAG_OCTET_STRING) ∧ constructedOf 4 = false := by
    decide
  simp [KEY_FIELDS, placed_integer _ _ 0 (by decide) p1, halg, placed_universal p3, placed_valueBytes _ _ _ _ p3,
    ed25519Key_complete s hs, VERSION_ZERO, hc4]

theorem lows_nil : ∀ q ∈ ([] : List (Nat × List Nat)), LowTlv q := by simp

theorem lows_cons {p : Nat × List Nat} {ps : List (Nat × List Nat)} (h1 : LowTlv p) (h2 : ∀ q ∈ ps, LowTlv q) :
    ∀ q ∈ p :: ps, LowTlv q := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact h1
  · exact h2 q hq

/-- `LowTlv` of an identifier of the profile, its length by `simp`. -/
macro "low1" : term => `(low_of _ _ (by decide) (by decide) (by decide)
  (by simp [tlvs, tlv_length, derLength_lt, OID_SECP256R1, OID_EC_PUBLIC_KEY, OID_ED25519, *]))

theorem step_params (bytes : List Nat) (m : DerItem) (pk : Option (List Nat))
    (h : Placed bytes m 0xA0 (tlvs [(6, OID_SECP256R1)])) (fits : bytes.length ≤ MAX_LENGTH) :
    p256Step bytes (.ok (0, pk)) m = .ok (1, pk) := by
  obtain ⟨hk, ht, hc⟩ := placed_fields h
  obtain ⟨parts, hp, hall⟩ := placed_children _ _ 0xA0 [(6, OID_SECP256R1)] 1 h (by decide)
    (lows_cons low1 lows_nil)
    (by decide) fits
  obtain ⟨c1, rfl, q1⟩ := allPlaced_one hall
  unfold p256Step
  simp only
  rw [if_neg (by rw [hk, hc, ht]; decide), hp]
  simp [ht, placed_curve _ _ q1, LOW_TAG_MASK]

theorem step_public (bytes : List Nat) (m : DerItem) (point : List Nat) (t : Nat) (pk : Option (List Nat))
    (hpl : point.length = 65) (hhead : point.head? = some 4) (ht1 : t ≤ 1)
    (h : Placed bytes m 0xA1 (tlvs [(3, 0 :: point)])) (fits : bytes.length ≤ MAX_LENGTH) :
    p256Step bytes (.ok (t, pk)) m = .ok (2, some point) := by
  obtain ⟨hk, ht, hc⟩ := placed_fields h
  obtain ⟨parts, hp, hall⟩ := placed_children _ _ 0xA1 [(3, 0 :: point)] 1 h (by decide)
    (lows_cons low1 lows_nil)
    (by simp) fits
  obtain ⟨c1, rfl, q1⟩ := allPlaced_one hall
  have hne : point ≠ [] := by intro e; rw [e] at hpl; simp at hpl
  have h1 : getAt point 1 = some 4 := by
    cases point with
    | nil => exact absurd rfl hne
    | cons x xs => simp at hhead; subst hhead; rfl
  unfold p256Step
  simp only
  rw [if_neg (by rw [hk, hc, ht]; simp; exact ⟨by decide, by decide, by simp [LOW_TAG_MASK]; omega⟩), hp]
  simp [ht, placed_bits _ _ _ hne q1, hpl, P256_POINT_OCTETS, h1, UNCOMPRESSED, LOW_TAG_MASK]

theorem p256Key_complete (s : List Nat) (hs : s.length = 32) (params : Bool) (point : Option (List Nat))
    (hp : PointShape point) : p256Key (ecPrivateKey s params point) = .ok ⟨.p256, s, point⟩ := by
  have hc4 : (readTagClass 4 = .universalTag ∧ 4 &&& LOW_TAG_MASK = TAG_OCTET_STRING) ∧ constructedOf 4 = false := by
    decide
  have h48 : (decide (readTagClass 48 = DerClass.universalTag) && decide (48 &&& LOW_TAG_MASK = TAG_SEQUENCE) &&
    decide (constructedOf 48 = true)) = true := by decide
  have h48p : (readTagClass 48 = DerClass.universalTag ∧ 48 &&& LOW_TAG_MASK = TAG_SEQUENCE) ∧
    constructedOf 48 = true := by decide
  cases params <;> cases point with
  | none =>
    first
    | have e : ecPrivateKey s false none = tlv 48 (tlvs [(2, [1]), (4, s)]) := by
        simp [ecPrivateKey, ecParameters, ecPublic, tlvs, id_p256]
      have fits : (tlv 48 (tlvs [(2, [1]), (4, s)])).length ≤ MAX_LENGTH := by
        apply fits_of; simp [tlvs, tlv_length, hs, derLength_lt]
      rw [e]
      obtain ⟨inner, hi, pi⟩ := readDer_complete 48 _ low1 fits
      obtain ⟨parts, hpp, hall⟩ := placed_children _ inner 48 _ MAX_EC_KEY_FIELDS pi (by decide)
        (lows_cons low1 (lows_cons low1 lows_nil))
        (by simp [MAX_EC_KEY_FIELDS]) fits
      obtain ⟨m1, m2, rfl, q1, q2⟩ := allPlaced_two hall
      unfold p256Key; rw [hi]; dsimp only; rw [placed_universal pi, hpp]
      simp [h48, EC_KEY_FIELDS, placed_integer _ _ 1 (by decide) q1, placed_universal q2, placed_valueBytes _ _ _ _ q2,
        hs, EC_KEY_VERSION, PRIVATE_KEY_OCTETS, hc4, h48p]
    | have e : ecPrivateKey s true none = tlv 48 (tlvs [(2, [1]), (4, s), (0xA0, tlvs [(6, OID_SECP256R1)])]) := by
        simp [ecPrivateKey, ecParameters, ecPublic, tlvs, id_p256]
      have fits : (tlv 48 (tlvs [(2, [1]), (4, s), (0xA0, tlvs [(6, OID_SECP256R1)])])).length ≤ MAX_LENGTH := by
        apply fits_of; simp [tlvs, tlv_length, hs, derLength_lt, OID_SECP256R1]
      rw [e]
      obtain ⟨inner, hi, pi⟩ := readDer_complete 48 _ low1 fits
      obtain ⟨parts, hpp, hall⟩ := placed_children _ inner 48 _ MAX_EC_KEY_FIELDS pi (by decide)
        (lows_cons low1 (lows_cons low1 (lows_cons low1 lows_nil)))
        (by simp [MAX_EC_KEY_FIELDS]) fits
      obtain ⟨m1, m2, m3, rfl, q1, q2, q3⟩ := allPlaced_three hall
      unfold p256Key; rw [hi]; dsimp only; rw [placed_universal pi, hpp]
      simp [h48, EC_KEY_FIELDS, placed_integer _ _ 1 (by decide) q1, placed_universal q2, placed_valueBytes _ _ _ _ q2,
        hs, EC_KEY_VERSION, PRIVATE_KEY_OCTETS, hc4, h48p, EC_PARAMETERS_TAG, step_params _ _ none q3 fits]
  | some point =>
    obtain ⟨hpl, hhead, _⟩ := hp
    first
    | have e : ecPrivateKey s false (some point) =
          tlv 48 (tlvs [(2, [1]), (4, s), (0xA1, tlvs [(3, 0 :: point)])]) := by
        simp [ecPrivateKey, ecParameters, ecPublic, tlvs, id_p256]
      have fits : (tlv 48 (tlvs [(2, [1]), (4, s), (0xA1, tlvs [(3, 0 :: point)])])).length ≤ MAX_LENGTH := by
        apply fits_of; simp [tlvs, tlv_length, hs, hpl, derLength_lt]
      rw [e]
      obtain ⟨inner, hi, pi⟩ := readDer_complete 48 _ low1 fits
      obtain ⟨parts, hpp, hall⟩ := placed_children _ inner 48 _ MAX_EC_KEY_FIELDS pi (by decide)
        (lows_cons low1 (lows_cons low1 (lows_cons low1 lows_nil)))
        (by simp [MAX_EC_KEY_FIELDS]) fits
      obtain ⟨m1, m2, m3, rfl, q1, q2, q3⟩ := allPlaced_three hall
      unfold p256Key; rw [hi]; dsimp only; rw [placed_universal pi, hpp]
      simp [h48, EC_KEY_FIELDS, placed_integer _ _ 1 (by decide) q1, placed_universal q2, placed_valueBytes _ _ _ _ q2,
        hs, EC_KEY_VERSION, PRIVATE_KEY_OCTETS, hc4, h48p, EC_PARAMETERS_TAG,
        step_public _ _ point 0 none hpl hhead (by decide) q3 fits]
    | have e : ecPrivateKey s true (some point) =
          tlv 48 (tlvs [(2, [1]), (4, s), (0xA0, tlvs [(6, OID_SECP256R1)]), (0xA1, tlvs [(3, 0 :: point)])]) := by
        simp [ecPrivateKey, ecParameters, ecPublic, tlvs, id_p256]
      have fits : (tlv 48 (tlvs [(2, [1]), (4, s), (0xA0, tlvs [(6, OID_SECP256R1)]),
          (0xA1, tlvs [(3, 0 :: point)])])).length ≤ MAX_LENGTH := by
        apply fits_of; simp [tlvs, tlv_length, hs, hpl, derLength_lt, OID_SECP256R1]
      rw [e]
      obtain ⟨inner, hi, pi⟩ := readDer_complete 48 _ low1 fits
      obtain ⟨parts, hpp, hall⟩ := placed_children _ inner 48 _ MAX_EC_KEY_FIELDS pi (by decide)
        (lows_cons low1 (lows_cons low1 (lows_cons low1 (lows_cons low1 lows_nil))))
        (by simp [MAX_EC_KEY_FIELDS]) fits
      obtain ⟨m1, m2, m3, m4, rfl, q1, q2, q3, q4⟩ := allPlaced_four hall
      unfold p256Key; rw [hi]; dsimp only; rw [placed_universal pi, hpp]
      simp [h48, EC_KEY_FIELDS, placed_integer _ _ 1 (by decide) q1, placed_universal q2, placed_valueBytes _ _ _ _ q2,
        hs, EC_KEY_VERSION, PRIVATE_KEY_OCTETS, hc4, h48p, EC_PARAMETERS_TAG, step_params _ _ none q3 fits,
        step_public _ _ point 1 none hpl hhead (by decide) q4 fits]

theorem ecPrivateKey_length (s : List Nat) (hs : s.length = 32) (params : Bool) (point : Option (List Nat))
    (hp : PointShape point) : (ecPrivateKey s params point).length ≤ 123 := by
  cases params <;> cases point with
  | none => simp [ecPrivateKey, ecParameters, ecPublic, tlv_length, hs, derLength_lt, ID_SECP256R1]
  | some point =>
    obtain ⟨hpl, _, _⟩ := hp
    simp [ecPrivateKey, ecParameters, ecPublic, tlv_length, hs, hpl, derLength_lt, ID_SECP256R1]

theorem p256_complete (s : List Nat) (hs : s.length = 32) (params : Bool) (point : Option (List Nat))
    (hp : PointShape point) : readPkcs8 (p256Encoding s params point) = .ok ⟨.p256, s, point⟩ := by
  generalize hE : ecPrivateKey s params point = E
  have hEl : E.length ≤ 123 := hE ▸ ecPrivateKey_length s hs params point hp
  have e : p256Encoding s params point =
      tlv 48 (tlvs [(2, [0]), (48, tlvs [(6, OID_EC_PUBLIC_KEY), (6, OID_SECP256R1)]), (4, E)]) := by
    simp [p256Encoding, ecAlgorithm, tlvs, hE, id_ec, id_p256]
  have hdl := derLength_length E.length (by omega)
  have hlen : (tlvs [(2, [0]), (48, tlvs [(6, OID_EC_PUBLIC_KEY), (6, OID_SECP256R1)]), (4, E)]).length ≤ 160 := by
    simp [tlvs, tlv_length, derLength_lt, OID_EC_PUBLIC_KEY, OID_SECP256R1]; omega
  have hdl2 := derLength_length (tlvs [(2, [0]), (48, tlvs [(6, OID_EC_PUBLIC_KEY), (6, OID_SECP256R1)]), (4, E)]).length
    (by omega)
  have fits : (p256Encoding s params point).length ≤ MAX_LENGTH := by
    apply fits_of; rw [e, tlv_length]; omega
  rw [e] at fits ⊢
  have lowE : LowTlv (4, E) := low_of _ _ (by decide) (by decide) (by decide) (by omega)
  obtain ⟨root, hr, pr⟩ := readDer_complete 48 _ (low_of _ _ (by decide) (by decide) (by decide) (by omega)) fits
  obtain ⟨fields, hf, hall⟩ := placed_children _ root 48 _ MAX_KEY_FIELDS pr (by decide)
    (lows_cons low1 (lows_cons low1 (lows_cons lowE lows_nil))) (by simp [MAX_KEY_FIELDS]) fits
  obtain ⟨f1, f2, f3, rfl, p1, p2, p3⟩ := allPlaced_three hall
  obtain ⟨parts, hp2, hallp⟩ := placed_children _ _ 48 [(6, OID_EC_PUBLIC_KEY), (6, OID_SECP256R1)] ALGORITHM_FIELDS p2
    (by decide) (lows_cons low1 (lows_cons low1 lows_nil)) (by simp [ALGORITHM_FIELDS]) fits
  obtain ⟨a1, a2, rfl, o1, o2⟩ := allPlaced_two hallp
  have hoid := placed_oid _ _ _ o1 oid_ec
  have hcurve := placed_curve _ _ o2
  have halg : keyAlgorithm (tlv 48 (tlvs [(2, [0]), (48, tlvs [(6, OID_EC_PUBLIC_KEY), (6, OID_SECP256R1)]),
      (4, E)])) f2 = some .p256 := by
    unfold keyAlgorithm
    rw [placed_universal p2, hp2]
    simp [hoid, hcurve, ALGORITHM_FIELDS]
    decide
  unfold readPkcs8
  rw [hr]; dsimp only
  rw [placed_universal pr, hf]
  simp only [show (decide (readTagClass 48 = DerClass.universalTag) && decide (48 &&& LOW_TAG_MASK = TAG_SEQUENCE) &&
    decide (constructedOf 48 = true)) = true by decide]
  have hc4 : (readTagClass 4 = .universalTag ∧ 4 &&& LOW_TAG_MASK = TAG_OCTET_STRING) ∧ constructedOf 4 = false := by
    decide
  have hkey : p256Key E = .ok ⟨.p256, s, point⟩ := by rw [← hE]; exact p256Key_complete s hs params point hp
  simp [KEY_FIELDS, placed_integer _ _ 0 (by decide) p1, halg, placed_universal p3, placed_valueBytes _ _ _ _ p3,
    hkey, VERSION_ZERO, hc4]

/-! ### Soundness: the reader's pieces -/

def classCode : DerClass → Nat
  | .universalTag => 0
  | .applicationTag => 1
  | .contextTag => 2
  | .privateTag => 3

theorem initial_eq : ∀ i, i < 256 →
    i = classCode (readTagClass i) * 64 + (if constructedOf i then 32 else 0) + (i &&& LOW_TAG_MASK) := by
  decide +kernel

/-- A read item: its identifier octet, bounds and octets. -/
theorem read_seg (bytes : List Nat) (octets : ∀ o ∈ bytes, o < 256) (first limit : Nat) (it : DerItem)
    (h : readItem bytes first limit = some it) (ht : it.tag < HIGH_TAG_FORM) (hf : 1 ≤ first) :
    it.first = first ∧ first < it.content ∧ it.content ≤ it.after ∧ it.after ≤ limit ∧ limit ≤ bytes.length + 1 ∧
      it.first = first ∧
      seg bytes first it.after = tlv (classCode it.kind * 64 + (if it.constructed then 32 else 0) + it.tag)
        (seg bytes it.content it.after) ∧
      valueBytes bytes it = some (seg bytes it.content it.after) := by
  obtain ⟨e1, e2, e3, e4, e5, e6, initial, hi, ik, it', ic, hs⟩ := readItem_sound bytes octets first limit it h ht hf
  refine ⟨e1, e3, e4, e5, e6, e1, ?_, valueBytes_seg bytes it (by omega) e4 (by omega)⟩
  have hl := seg_length bytes it.content it.after (by omega) e4 (by omega)
  rw [seg_append bytes first it.content it.after hf (by omega) e4, hs, ik, ic, it', ← initial_eq initial hi]
  unfold tlv; rw [hl]

/-- The items `children` reads, from `start` to `limit`. -/
def Chain (bytes : List Nat) (limit : Nat) : Nat → List DerItem → Prop
  | start, [] => limit ≤ start
  | start, m :: ms => readItem bytes start limit = some m ∧ Chain bytes limit m.after ms

theorem childrenLoop_chain (bytes : List Nat) (parent : DerItem) (limit scratch : Nat) (items out : List DerItem)
    (h : childrenLoop bytes parent limit scratch items = some out) :
    ∃ new, out = items ++ new ∧ Chain bytes parent.after scratch new ∧ (items.length ≤ limit → out.length ≤ limit) := by
  rw [childrenLoop_unfold] at h
  split at h
  · split at h
    · exact absurd h (by simp)
    · rename_i hlt hcount
      split at h
      · exact absurd h (by simp)
      · rename_i item hi
        have := readItem_after bytes scratch parent.after item hi
        obtain ⟨new, hn, hc, hl⟩ := childrenLoop_chain bytes parent limit item.after (items ++ [item]) out h
        refine ⟨item :: new, by simp [hn], ⟨hi, hc⟩, fun _ => hl (by simp; omega)⟩
  · rename_i hge
    cases h
    exact ⟨[], by simp, by simp [Chain]; omega, id⟩
termination_by parent.after - scratch

theorem boundedChildren_chain (bytes : List Nat) (parent : DerItem) (limit : Nat) (out : List DerItem)
    (h : boundedChildren bytes parent limit = some out) :
    parent.constructed = true ∧ parent.content ≤ parent.after ∧ Chain bytes parent.after parent.content out ∧
      out.length ≤ limit := by
  unfold boundedChildren at h
  split at h
  · exact absurd h (by simp)
  · rename_i hc
    obtain ⟨new, hn, hch, hl⟩ := childrenLoop_chain bytes parent limit parent.content [] out h
    simp at hn; subst hn
    simp only [Bool.not_eq_true', not_or, Bool.not_eq_false] at hc
    exact ⟨hc.1, by omega, hch, hl (by simp)⟩

end NetCrypto.Pkcs8Proof
