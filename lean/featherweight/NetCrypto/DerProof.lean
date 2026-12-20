import NetCrypto.DerSpec
import NetCrypto.DerImpl
import NetCrypto.RsaProof

/-!
The DER reader of `standard_source/NetDer/net_der.brava` (model `DerImpl`)
against X.690 DER (`DerSpec`).

Main results:
* `derPair_iff`: the prefix shared by `rsa_public_key` and
  `verify_ecdsa_sha256` (`read_der`, `universal(top, TAG_SEQUENCE, TRUE)`,
  `children` with two members, `unsigned_integer` of both) succeeds on an
  octet string `enc` of at most `MAX_LENGTH` octets exactly when `enc` is
  the DER encoding of SEQUENCE { INTEGER a, INTEGER b } with `a, b ≥ 0`
  (the whole input, nothing after it), and returns the minimal big-endian
  octets of `a` and `b`; `derPair_sound` is the direction without the
  length bound;
* `rsaPublicKey_spec`: `rsa_public_key` accepts exactly the DER encodings
  of an `RSAPublicKey` in the TLS profile (`RsaSpec.ProfileKey`), for every
  octet string;
* `ecdsaSignature_spec`: the same prefix for an `ECDSA-Sig-Value`, in the
  form the `verify_ecdsa_sha256` model takes (the octets and values of `r`
  and `s`).
-/
namespace NetCrypto.DerProof

open NetCrypto.DerSpec NetCrypto.DerImpl
open NetCrypto.P256Scalar

/-! ### Octet access -/

/-- The octets at cursors `a .. b - 1`. -/
def seg (bytes : List Nat) (a b : Nat) : List Nat := (bytes.drop (a - 1)).take (b - a)

theorem getAt_app (pre rest : List Nat) (j : Nat) : getAt (pre ++ rest) (pre.length + 1 + j) = rest[j]? := by
  unfold getAt
  rw [if_pos (by omega), show pre.length + 1 + j - 1 = pre.length + j by omega,
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

theorem getAt_some (bytes : List Nat) (i x : Nat) (h : getAt bytes i = some x) :
    1 ≤ i ∧ i ≤ bytes.length ∧ x ∈ bytes := by
  unfold getAt at h
  split at h
  · have hl : i - 1 < bytes.length := by
      rcases Nat.lt_or_ge (i - 1) bytes.length with hl | hl
      · exact hl
      · rw [List.getElem?_eq_none hl] at h; exact absurd h (by simp)
    refine ⟨by omega, by omega, ?_⟩
    rw [List.getElem?_eq_getElem hl] at h
    cases h; exact List.getElem_mem hl
  · exact absurd h (by simp)

theorem seg_append (bytes : List Nat) (a b c : Nat) (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    seg bytes a c = seg bytes a b ++ seg bytes b c := by
  unfold seg
  rw [show c - a = (b - a) + (c - b) by omega, List.take_add, List.drop_drop,
    show a - 1 + (b - a) = b - 1 by omega]

theorem seg_length (bytes : List Nat) (a b : Nat) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ bytes.length + 1) :
    (seg bytes a b).length = b - a := by
  unfold seg; simp only [List.length_take, List.length_drop]; omega

theorem seg_single (bytes : List Nat) (a x : Nat) (h : getAt bytes a = some x) : seg bytes a (a + 1) = [x] := by
  have ⟨h1, h2, _⟩ := getAt_some bytes a x h
  unfold getAt at h; rw [if_pos h1] at h
  have hl : a - 1 < bytes.length := by omega
  rw [List.getElem?_eq_getElem hl] at h
  cases h
  unfold seg
  rw [show a + 1 - a = 1 by omega, List.drop_eq_getElem_cons hl]
  rfl

theorem seg_all (bytes : List Nat) : seg bytes 1 (bytes.length + 1) = bytes := by
  unfold seg; simp

theorem mem_seg (bytes : List Nat) (a b o : Nat) (h : o ∈ seg bytes a b) : o ∈ bytes :=
  List.mem_of_mem_drop (List.mem_of_mem_take h)

/-! ### Small decided facts -/

theorem width_eq : ∀ k, k < 128 → (128 + k) &&& LOW_SEVEN_MASK = k := by decide +kernel

theorem long_initial : ∀ i, i < 256 → 128 ≤ i → i = 128 + (i &&& LOW_SEVEN_MASK) := by decide +kernel

theorem sequence_initial : ∀ i, i < 256 → readTagClass i = .universalTag → i &&& LOW_TAG_MASK = 16 →
    constructedOf i = true → i = 48 := by decide +kernel

theorem integer_initial : ∀ i, i < 256 → readTagClass i = .universalTag → i &&& LOW_TAG_MASK = 2 →
    constructedOf i = false → i = 2 := by decide +kernel

theorem identifier_values : identifierOctet 0 true SEQUENCE_TAG = 48 ∧ identifierOctet 0 false INTEGER_TAG = 2 := by
  decide

theorem fold_ge (l : List Nat) : ∀ v, v ≤ l.foldl (fun v o => v * 256 + o) v := by
  induction l with
  | nil => intro v; exact Nat.le_refl _
  | cons o l ih => intro v; simp only [List.foldl_cons]; exact Nat.le_trans (by omega) (ih _)

/-! ### `read_length` -/

theorem lengthFold_complete (start limit : Nat) (post : List Nat) :
    ∀ (l pre sg : List Nat) (len : Nat), sg.length = l.length → start ≤ pre.length →
      (pre.length = start → sg.head? ≠ some 0) → (l ≠ [] → pre.length + 1 + l.length ≤ limit) →
      sg.foldl (fun v o => v * 256 + o) len ≤ ELEMENT_COUNT_LAST →
      l.foldl (lengthStep (pre ++ sg ++ post) start limit) (some (len, pre.length + 1)) =
        some (sg.foldl (fun v o => v * 256 + o) len, pre.length + 1 + l.length) := by
  intro l
  induction l with
  | nil =>
    intro pre sg len hl _ _ _ _
    have : sg = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
    subst this; simp
  | cons i l ih =>
    intro pre sg len hl hs hz hlim hb
    cases sg with
    | nil => simp at hl
    | cons o sg =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      have hget : getAt (pre ++ o :: sg ++ post) (pre.length + 1) = some o := by
        have := getAt_app pre (o :: sg ++ post) 0
        simpa [List.append_assoc] using this
      have hz' : ¬ (pre.length + 1 = start + 1 ∧ o = 0) := by
        intro ⟨h1, h2⟩; exact hz (by omega) (by simp [h2])
      have hnext : lengthNext len o ≤ ELEMENT_COUNT_LAST := by
        have := fold_ge sg (len * 256 + o)
        simp only [List.foldl_cons] at hb
        unfold lengthNext LENGTH_RADIX; omega
      have hstep : lengthStep (pre ++ o :: sg ++ post) start limit (some (len, pre.length + 1)) i =
          some (lengthNext len o, pre.length + 1 + 1) := by
        have hlt : ¬ limit ≤ pre.length + 1 := by have := hlim (by simp); simp at this; omega
        simp only [lengthStep, hlt, if_false, hget, hz']
        simp [Nat.not_lt.mpr hnext]
      simp only [List.foldl_cons, hstep]
      have := ih (pre ++ [o]) sg (lengthNext len o) hl (by simp; omega) (by simp; omega)
        (by intro hne; have := hlim (by simp); simp at this ⊢; omega)
        (by simp only [List.foldl_cons] at hb; exact hb)
      have heq : pre ++ [o] ++ sg ++ post = pre ++ o :: sg ++ post := by simp
      rw [heq, show (pre ++ [o]).length + 1 = pre.length + 1 + 1 by simp] at this
      rw [this]
      simp only [List.length_cons]
      unfold lengthNext LENGTH_RADIX
      congr 2; omega

theorem derLength_length (L : Nat) (h : L < 2 ^ 32) : (derLength L).length ≤ 5 := by
  unfold derLength
  split
  · simp
  · simp only [List.length_cons]
    have := natOctets_length_le 4 L (by simpa using h)
    omega

theorem readLength_complete (pre post : List Nat) (L start limit : Nat) (hs : start = pre.length + 1)
    (hlim : start + (derLength L).length ≤ limit) (hL : L < 2 ^ 32) :
    readLength (pre ++ derLength L ++ post) start limit = some ⟨L, start + (derLength L).length⟩ := by
  subst hs
  unfold readLength
  rw [if_neg (by have : 0 < (derLength L).length := by unfold derLength; split <;> simp
                 omega)]
  by_cases hshort : L < 128
  · have hd : derLength L = [L] := by unfold derLength; rw [if_pos hshort]
    have hget : getAt (pre ++ derLength L ++ post) (pre.length + 1) = some L := by
      have := getAt_app pre (derLength L ++ post) 0
      simpa [hd, List.append_assoc] using this
    rw [hget]; dsimp only
    rw [if_pos (by unfold SHORT_LENGTH_LIMIT; exact hshort), hd]; rfl
  · obtain ⟨ds, hds⟩ : ∃ ds, ds = natOctets L := ⟨_, rfl⟩
    have hd : derLength L = (128 + ds.length) :: ds := by unfold derLength; rw [if_neg hshort, hds]
    have hne : ds ≠ [] := by rw [hds]; exact natOctets_ne_nil L (by omega)
    have hk1 : 1 ≤ ds.length := by cases hc : ds with | nil => exact absurd hc hne | cons _ _ => simp
    have hk4 : ds.length ≤ 4 := by rw [hds]; exact natOctets_length_le 4 L (by simpa using hL)
    have hget : getAt (pre ++ derLength L ++ post) (pre.length + 1) = some (128 + ds.length) := by
      have := getAt_app pre (derLength L ++ post) 0
      simpa [hd, List.append_assoc] using this
    rw [hget]; dsimp only
    rw [if_neg (by unfold SHORT_LENGTH_LIMIT; omega), width_eq _ (by omega)]
    rw [if_neg (by rw [hd] at hlim; simp at hlim; unfold LONG_LENGTH_MAX_OCTETS; omega)]
    have hfold := lengthFold_complete (pre.length + 1) limit post (List.range' 1 ds.length) (pre ++ [128 + ds.length])
      ds 0 (by simp) (by simp) (by intro _; rw [hds]; exact natOctets_head L (by omega))
      (by intro _; rw [hd] at hlim; simp at hlim ⊢; omega)
      (by show octetsValue ds ≤ _; rw [hds, octetsValue_natOctets]; unfold ELEMENT_COUNT_LAST MAX_LENGTH; omega)
    have heq : pre ++ [128 + ds.length] ++ ds ++ post = pre ++ derLength L ++ post := by
      rw [hd]; simp
    rw [heq] at hfold
    simp only [List.length_append, List.length_singleton, List.length_range'] at hfold
    rw [hfold]
    have hv : ds.foldl (fun v o => v * 256 + o) 0 = L := by
      show octetsValue ds = L; rw [hds, octetsValue_natOctets]
    dsimp only
    rw [hv, if_neg (by unfold SHORT_LENGTH_LIMIT; omega), hd]
    simp only [List.length_cons]
    congr 2; omega

theorem lengthFold_sound (bytes : List Nat) (start limit : Nat) :
    ∀ (l : List Nat) (len cur x c' : Nat),
      l.foldl (lengthStep bytes start limit) (some (len, cur)) = some (x, c') →
      c' = cur + l.length ∧ (l ≠ [] → 1 ≤ cur ∧ c' ≤ limit ∧ c' ≤ bytes.length + 1) ∧
      x = (seg bytes cur c').foldl (fun v o => v * 256 + o) len ∧
      (l ≠ [] → cur = start + 1 → (seg bytes cur c').head? ≠ some 0) := by
  intro l
  induction l with
  | nil =>
    intro len cur x c' h
    simp only [List.foldl_nil, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨by simp, by simp, ?_, by simp⟩
    simp [seg]
  | cons i l ih =>
    intro len cur x c' h
    simp only [List.foldl_cons] at h
    -- the first step
    cases hs : lengthStep bytes start limit (some (len, cur)) i with
    | none =>
      rw [hs] at h
      have : ∀ m : List Nat, m.foldl (lengthStep bytes start limit) none = none := by
        intro m; induction m with
        | nil => rfl
        | cons _ _ ihm => simpa [lengthStep] using ihm
      rw [this] at h; exact absurd h (by simp)
    | some st =>
      rw [hs] at h
      unfold lengthStep at hs
      simp only at hs
      split at hs
      · exact absurd hs (by simp)
      · rename_i hlim
        split at hs
        · exact absurd hs (by simp)
        · rename_i o hget
          split at hs
          · exact absurd hs (by simp)
          · rename_i hz
            split at hs
            · exact absurd hs (by simp)
            · cases hs
              obtain ⟨hc, hne, hx, _⟩ := ih _ _ _ _ h
              have ⟨g1, g2, _⟩ := getAt_some bytes cur o hget
              have hsplit : seg bytes cur c' = o :: seg bytes (cur + 1) c' := by
                rw [seg_append bytes cur (cur + 1) c' g1 (by omega) (by omega), seg_single bytes cur o hget]; rfl
              refine ⟨by simp; omega, ?_, ?_, ?_⟩
              · intro _
                by_cases hl : l = []
                · subst hl; simp at hc; omega
                · have := hne hl; omega
              · rw [hsplit, hx]; rfl
              · intro _ hcs; rw [hsplit]; simp; omega

theorem readLength_sound (bytes : List Nat) (octets : ∀ o ∈ bytes, o < 256) (start limit : Nat) (r : LengthField)
    (h : readLength bytes start limit = some r) :
    start < r.after ∧ r.after ≤ limit ∧ r.after ≤ bytes.length + 1 ∧ 1 ≤ start ∧
      seg bytes start r.after = derLength r.length := by
  unfold readLength at h
  split at h
  · exact absurd h (by simp)
  · rename_i hsl
    split at h
    · exact absurd h (by simp)
    · rename_i initial hget
      have ⟨g1, g2, gm⟩ := getAt_some bytes start initial hget
      have hi := octets _ gm
      dsimp only at h
      split at h
      · rename_i hshort
        cases h
        refine ⟨by simp, by simp; omega, by simp; omega, g1, ?_⟩
        simp only
        rw [seg_single bytes start initial hget]
        unfold derLength; rw [if_pos (by unfold SHORT_LENGTH_LIMIT at hshort; exact hshort)]
      · rename_i hlong
        split at h
        · exact absurd h (by simp)
        · rename_i hw
          split at h
          · exact absurd h (by simp)
          · rename_i len c' hf
            split at h
            · exact absurd h (by simp)
            · rename_i hmin
              cases h
              unfold SHORT_LENGTH_LIMIT at hlong hmin
              unfold LONG_LENGTH_MAX_OCTETS at hw
              have hl : List.range' 1 (initial &&& LOW_SEVEN_MASK) ≠ [] := by
                intro he; have := congrArg List.length he; simp at this; omega
              obtain ⟨hc, hb, hx, hz⟩ := lengthFold_sound bytes start limit _ 0 (start + 1) len c' hf
              simp only [List.length_range'] at hc
              obtain ⟨_, hb2, hb3⟩ := hb hl
              have hz' := hz hl rfl
              obtain ⟨s, hsd⟩ : ∃ s, s = seg bytes (start + 1) c' := ⟨_, rfl⟩
              rw [← hsd] at hx hz'
              have hso : ∀ o ∈ s, o < 256 := fun o ho => octets o (mem_seg _ _ _ _ (hsd ▸ ho))
              have hslen : s.length = initial &&& LOW_SEVEN_MASK := by
                rw [hsd, seg_length bytes _ _ (by omega) (by omega) hb3]; omega
              have hnat : natOctets len = s := by
                rw [hx]; exact natOctets_octetsValue s hso hz'
              refine ⟨by simp; omega, hb2, hb3, g1, ?_⟩
              simp only
              rw [seg_append bytes start (start + 1) c' g1 (by omega) (by omega), seg_single bytes start initial hget]
              unfold derLength
              rw [if_neg (by omega), hnat, hslen, ← long_initial initial hi (by omega), ← hsd]
              rfl

/-! ### `read_identifier` and `read_item` -/

theorem readIdentifier_low (bytes : List Nat) (initial start limit : Nat) (h : initial &&& LOW_TAG_MASK ≠ HIGH_TAG_FORM) :
    readIdentifier bytes initial start limit = some ⟨readTagClass initial, initial &&& LOW_TAG_MASK, start⟩ := by
  unfold readIdentifier; simp only; rw [if_pos h]

theorem readIdentifier_sound (bytes : List Nat) (initial start limit : Nat) (id : Identifier)
    (h : readIdentifier bytes initial start limit = some id) (ht : id.tag < HIGH_TAG_FORM) :
    id = ⟨readTagClass initial, initial &&& LOW_TAG_MASK, start⟩ := by
  unfold readIdentifier at h
  dsimp only at h
  split at h
  · cases h; rfl
  · split at h
    · exact absurd h (by simp)
    · split at h
      · exact absurd h (by simp)
      · split at h
        · exact absurd h (by simp)
        · have := (identifierLoop_after bytes _ limit 0 start id h).2; omega

theorem readItem_complete (pre post c : List Nat) (ident first limit : Nat) (hf : first = pre.length + 1)
    (hlim : first + 1 + (derLength c.length).length + c.length ≤ limit)
    (hlim2 : limit ≤ (pre ++ (ident :: derLength c.length ++ c) ++ post).length + 1)
    (hcur : (pre ++ (ident :: derLength c.length ++ c) ++ post).length ≤ MAX_LENGTH)
    (hid : ident &&& LOW_TAG_MASK ≠ HIGH_TAG_FORM)
    (heoc : ¬ (readTagClass ident = .universalTag ∧ ident &&& LOW_TAG_MASK = EOC_TAG)) (hc : c.length < 2 ^ 32) :
    readItem (pre ++ (ident :: derLength c.length ++ c) ++ post) first limit =
      some ⟨readTagClass ident, ident &&& LOW_TAG_MASK, constructedOf ident, first,
        first + 1 + (derLength c.length).length, first + 1 + (derLength c.length).length + c.length⟩ := by
  subst hf
  unfold readItem
  rw [if_neg (by omega)]
  have hget : getAt (pre ++ (ident :: derLength c.length ++ c) ++ post) (pre.length + 1) = some ident := by
    have := getAt_app pre (ident :: derLength c.length ++ c ++ post) 0
    simpa [List.append_assoc] using this
  rw [hget, Option.getD_some]; dsimp only
  rw [readIdentifier_low _ _ _ _ hid]; dsimp only
  rw [if_neg heoc]
  have hbytes : pre ++ (ident :: derLength c.length ++ c) ++ post = (pre ++ [ident]) ++ derLength c.length ++ (c ++ post) := by
    simp
  rw [hbytes, readLength_complete (pre ++ [ident]) (c ++ post) c.length (pre.length + 1 + 1) limit (by simp)
    (by omega) hc]
  dsimp only
  rw [if_neg (by omega)]
  rw [if_pos (by unfold CURSOR_LAST MAX_LENGTH; unfold MAX_LENGTH at hcur; simp at hlim2 hcur ⊢; omega)]

theorem readItem_sound (bytes : List Nat) (octets : ∀ o ∈ bytes, o < 256) (first limit : Nat) (it : DerItem)
    (h : readItem bytes first limit = some it) (ht : it.tag < HIGH_TAG_FORM) (hfirst : 1 ≤ first) :
    it.first = first ∧ 1 ≤ first ∧ first < it.content ∧ it.content ≤ it.after ∧ it.after ≤ limit ∧
      limit ≤ bytes.length + 1 ∧
      ∃ initial, initial < 256 ∧ it.kind = readTagClass initial ∧ it.tag = initial &&& LOW_TAG_MASK ∧
        it.constructed = constructedOf initial ∧ seg bytes first it.content = initial :: derLength (it.after - it.content) := by
  unfold readItem at h
  split at h
  · exact absurd h (by simp)
  · rename_i hg
    dsimp only at h
    split at h
    · exact absurd h (by simp)
    · rename_i tail htail
      split at h
      · exact absurd h (by simp)
      · split at h
        · exact absurd h (by simp)
        · rename_i size hsize
          split at h
          · exact absurd h (by simp)
          · rename_i hfit
            split at h
            · cases h
              rename_i hr
              have htl := readIdentifier_sound bytes _ _ _ tail htail ht
              subst htl
              obtain ⟨l1, l2, l3, l4, l5⟩ := readLength_sound bytes octets _ _ _ hsize
              simp only at l1 l2 l3 l4 l5
              have hgf : getAt bytes first = some ((getAt bytes first).getD 0) := by
                unfold getAt; rw [if_pos hfirst]
                rw [List.getElem?_eq_getElem (by omega)]; rfl
              have hi := octets _ (getAt_some bytes first _ hgf).2.2
              refine ⟨rfl, hfirst, by simp; omega, by simp, by simp; omega, by omega, _, hi, rfl, rfl, rfl, ?_⟩
              simp only
              rw [seg_append bytes first (first + 1) size.after hfirst (by omega) (by omega), seg_single bytes first _ hgf,
                l5, show size.after + size.length - size.after = size.length by omega]
              rfl
            · exact absurd h (by simp)

/-! ### `children` -/

theorem childrenLoop_unfold (bytes : List Nat) (parent : DerItem) (limit scratch : Nat) (items : List DerItem) :
    childrenLoop bytes parent limit scratch items =
      if scratch < parent.after then
        if limit ≤ items.length then none
        else match readItem bytes scratch parent.after with
          | none => none
          | some item => childrenLoop bytes parent limit item.after (items ++ [item])
      else some items := by
  rw [childrenLoop]
  split
  · split
    · rfl
    · split <;> rename_i h <;> simp [h]
  · rfl

theorem childrenLoop_prefix (bytes : List Nat) (parent : DerItem) (limit scratch : Nat) (items out : List DerItem)
    (h : childrenLoop bytes parent limit scratch items = some out) : items.length ≤ out.length := by
  rw [childrenLoop_unfold] at h
  split at h
  · split at h
    · exact absurd h (by simp)
    · split at h
      · exact absurd h (by simp)
      · rename_i item hi
        have := readItem_after bytes scratch parent.after item hi
        have := childrenLoop_prefix bytes parent limit item.after _ out h
        simp at this; omega
  · cases h; exact Nat.le_refl _
termination_by parent.after - scratch

theorem childrenLoop_two (bytes : List Nat) (parent : DerItem) (limit scratch : Nat) (m1 m2 : DerItem)
    (h : childrenLoop bytes parent limit scratch [] = some [m1, m2]) :
    scratch < parent.after ∧ readItem bytes scratch parent.after = some m1 ∧ m1.after < parent.after ∧
      readItem bytes m1.after parent.after = some m2 ∧ parent.after ≤ m2.after := by
  rw [childrenLoop_unfold] at h
  split at h
  · rename_i h0
    split at h
    · exact absurd h (by simp)
    · split at h
      · exact absurd h (by simp)
      · rename_i i1 hi1
        rw [childrenLoop_unfold] at h
        split at h
        · rename_i h1
          split at h
          · exact absurd h (by simp)
          · split at h
            · exact absurd h (by simp)
            · rename_i i2 hi2
              rw [childrenLoop_unfold] at h
              split at h
              · split at h
                · exact absurd h (by simp)
                · split at h
                  · exact absurd h (by simp)
                  · rename_i i3 _
                    have := childrenLoop_prefix _ _ _ _ _ _ h
                    simp at this
              · rename_i h2
                simp only [List.nil_append, List.cons_append, Option.some.injEq, List.cons.injEq,
                  and_true] at h
                obtain ⟨rfl, rfl⟩ := h
                exact ⟨h0, hi1, h1, hi2, by omega⟩
        · simp at h
  · simp at h

/-! ### `unsigned_integer` -/

/-- `unsigned_integer` after `value_bytes`. -/
def uCore (bytes : List Nat) : Option (List Nat) :=
  match getAt bytes 1 with
  | none => none
  | some first =>
    if CONTINUATION_BIT ≤ first then none
    else if first = 0 ∧ 1 < bytes.length then
      match getAt bytes 2 with
      | none => none
      | some second => if second < CONTINUATION_BIT then none else some (right bytes (bytes.length - 1))
    else some bytes

theorem unsignedInteger_eq (source : List Nat) (item : DerItem) :
    unsignedInteger source item = if !universal item TAG_INTEGER false then none else (valueBytes source item).bind uCore := by
  unfold unsignedInteger
  split
  · rfl
  · cases valueBytes source item <;> rfl

theorem valueBytes_seg (source : List Nat) (item : DerItem) (h1 : 1 ≤ item.content) (h2 : item.content ≤ item.after)
    (h3 : item.after ≤ source.length + 1) : valueBytes source item = some (seg source item.content item.after) := by
  unfold valueBytes
  rw [if_neg (by omega)]
  split
  · rename_i he; rw [he]; simp [seg]
  · unfold slice seg; congr 2; omega

theorem getAt_one (o : Nat) (t : List Nat) : getAt (o :: t) 1 = some o := rfl
theorem getAt_two (o b : Nat) (t : List Nat) : getAt (o :: b :: t) 2 = some b := rfl

theorem uCore_complete (a : Nat) : uCore (intContents a) = some (minimalOctets a) := by
  have hv := octetsValue_natOctets a
  unfold intContents minimalOctets
  cases hn : natOctets a with
  | nil =>
    rw [hn] at hv
    have : a = 0 := by rw [← hv]; rfl
    subst this; rfl
  | cons o os =>
    have ha : a ≠ 0 := by intro h0; subst h0; rw [natOctets_zero] at hn; simp at hn
    have ho : o ≠ 0 := by have := natOctets_head a (by omega); rw [hn] at this; simpa using this
    have ho2 : o < 256 := natOctets_octets a o (by rw [hn]; simp)
    rw [if_neg ha]
    dsimp only
    by_cases hb : 128 ≤ o
    · rw [if_pos hb]
      unfold uCore
      rw [getAt_one]; dsimp only
      rw [if_neg (by unfold CONTINUATION_BIT; omega), if_pos (by simp), getAt_two]; dsimp only
      rw [if_neg (by unfold CONTINUATION_BIT; omega)]
      simp [right]
    · rw [if_neg hb]
      unfold uCore
      rw [getAt_one]; dsimp only
      rw [if_neg (by unfold CONTINUATION_BIT; omega), if_neg (by omega)]

theorem uCore_sound (c A : List Nat) (octets : ∀ o ∈ c, o < 256) (h : uCore c = some A) :
    ∃ a, c = intContents a ∧ A = minimalOctets a := by
  unfold uCore at h
  cases c with
  | nil => exact absurd h (by simp [getAt])
  | cons o rest =>
    rw [getAt_one] at h; dsimp only at h
    split at h
    · exact absurd h (by simp)
    · rename_i hlt
      unfold CONTINUATION_BIT at hlt
      split at h
      · rename_i hz
        obtain ⟨rfl, hlen⟩ := hz
        cases rest with
        | nil => simp at hlen
        | cons b r =>
          rw [getAt_two] at h; dsimp only at h
          split at h
          · exact absurd h (by simp)
          · rename_i hb
            unfold CONTINUATION_BIT at hb
            cases h
            have hbr : ∀ x ∈ b :: r, x < 256 := fun x hx => octets x (List.mem_cons_of_mem _ hx)
            have hnat := natOctets_octetsValue (b :: r) hbr (by simp; omega)
            refine ⟨octetsValue (b :: r), ?_, ?_⟩
            · unfold intContents; rw [hnat]; simp only; rw [if_pos (by omega)]
            · have hne : octetsValue (b :: r) ≠ 0 := by
                intro h0; rw [h0, natOctets_zero] at hnat; simp at hnat
              unfold minimalOctets; rw [if_neg hne, hnat]; simp [right]
      · rename_i hnz
        cases h
        by_cases ho : o = 0
        · subst ho
          have : rest = [] := by
            cases rest with
            | nil => rfl
            | cons _ _ => simp at hnz
          subst this
          exact ⟨0, by unfold intContents; rw [natOctets_zero], by unfold minimalOctets; simp⟩
        · have hnat := natOctets_octetsValue (o :: rest) octets (by simpa using ho)
          have hne : octetsValue (o :: rest) ≠ 0 := by
            intro h0; rw [h0, natOctets_zero] at hnat; simp at hnat
          refine ⟨octetsValue (o :: rest), ?_, ?_⟩
          · unfold intContents; rw [hnat]; simp only; rw [if_neg (by omega)]
          · unfold minimalOctets; rw [if_neg hne, hnat]

/-! ### The common prefix of the two callers -/

theorem tlv_length (i : Nat) (c : List Nat) : (tlv i c).length = 1 + (derLength c.length).length + c.length := by
  simp [tlv]; omega

theorem intContents_ne_nil (a : Nat) : intContents a ≠ [] := by
  unfold intContents; split
  · simp
  · split <;> simp

theorem universal_iff (item : DerItem) (tag : Nat) (c : Bool) :
    universal item tag c = true ↔ item.kind = .universalTag ∧ item.tag = tag ∧ item.constructed = c := by
  simp [universal, and_assoc]

/-- An INTEGER member read by `read_item` and accepted by `unsigned_integer`. -/
theorem integer_item (enc : List Nat) (octets : ∀ o ∈ enc, o < 256) (first limit : Nat) (m : DerItem)
    (hm : readItem enc first limit = some m) (hf : 1 ≤ first) (A : List Nat) (hA : unsignedInteger enc m = some A) :
    ∃ a, first < m.after ∧ m.after ≤ limit ∧ limit ≤ enc.length + 1 ∧
      seg enc first m.after = tlv 2 (intContents a) ∧ A = minimalOctets a := by
  rw [unsignedInteger_eq] at hA
  split at hA
  · exact absurd hA (by simp)
  · rename_i hu
    have hu' : universal m TAG_INTEGER false = true := by simpa using hu
    obtain ⟨hk, ht, hc⟩ := (universal_iff _ _ _).mp hu'
    obtain ⟨e1, e2, e3, e4, e5, e6, initial, hi, ik, it, ic, hs⟩ :=
      readItem_sound enc octets first limit m hm (by rw [ht]; decide) hf
    have hi2 : initial = 2 := integer_initial initial hi (by rw [← ik, hk]) (by rw [← it, ht]; rfl) (by rw [← ic, hc])
    subst hi2
    rw [valueBytes_seg enc m (by omega) e4 (by omega)] at hA
    simp only [Option.bind_some] at hA
    obtain ⟨a, hca, hAa⟩ := uCore_sound _ A (fun o ho => octets o (mem_seg _ _ _ _ ho)) hA
    refine ⟨a, by omega, e5, e6, ?_, hAa⟩
    have hl := seg_length enc m.content m.after (by omega) e4 (by omega)
    rw [seg_append enc first m.content m.after hf (by omega) e4, hs, hca]
    rw [hca] at hl
    unfold tlv; rw [hl]

/-- Soundness: whatever the prefix accepts is the DER encoding of two
nonnegative INTEGERs (the whole input), and it returns their minimal octets.
No bound on the length is needed in this direction. -/
theorem derPair_sound (enc A B : List Nat) (octets : ∀ o ∈ enc, o < 256) (h : derPair enc = some (A, B)) :
    ∃ a b : Nat, enc = seqOfTwoIntegers a b ∧ A = minimalOctets a ∧ B = minimalOctets b := by
  unfold derPair at h
  split at h
  · exact absurd h (by simp)
  · rename_i top htop
    split at h
    · exact absurd h (by simp)
    · rename_i hseq
      split at h
      · exact absurd h (by simp)
      · rename_i members hmem
        split at h
        · exact absurd h (by simp)
        · rename_i hcount
          split at h
          · rename_i m1 m2 h1 h2
            split at h
            · rename_i A' B' hA hB
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              -- the members
              have hmem2 : members = [m1, m2] := by
                unfold FIELDS at hcount h2
                rcases members with _ | ⟨x, _ | ⟨y, _ | ⟨z, rest⟩⟩⟩
                · simp at hcount
                · simp at hcount
                · simp at h1 h2; rw [h1, h2]
                · simp at hcount
              subst hmem2
              -- the top item
              simp only [readDer] at htop
              split at htop
              · exact absurd htop (by simp)
              · rename_i top' htop'
                split at htop
                · rename_i hbound
                  simp only [Option.some.injEq] at htop
                  subst htop
                  have hu : universal top' TAG_SEQUENCE true = true := by simpa using hseq
                  obtain ⟨hk, ht, hc⟩ := (universal_iff _ _ _).mp hu
                  obtain ⟨_, _, t3, t4, _, _, initial, hi, ik, it, ic, hs⟩ :=
                    readItem_sound enc octets 1 _ top' htop' (by rw [ht]; decide) (Nat.le_refl _)
                  have hi48 : initial = 48 :=
                    sequence_initial initial hi (by rw [← ik, hk]) (by rw [← it, ht]; rfl) (by rw [← ic, hc])
                  subst hi48
                  -- the two members
                  unfold children boundedChildren at hmem
                  rw [if_neg (by simp [hc]; omega)] at hmem
                  obtain ⟨c0, r1, c1, r2, c2⟩ := childrenLoop_two enc top' MAX_LENGTH _ m1 m2 hmem
                  obtain ⟨a, a1, a2, _, sa, rfl⟩ := integer_item enc octets _ _ m1 r1 (by omega) A' hA
                  obtain ⟨b, b1, b2, _, sb, rfl⟩ := integer_item enc octets _ _ m2 r2 (by omega) B' hB
                  refine ⟨a, b, ?_, rfl, rfl⟩
                  have hlen := seg_length enc top'.content top'.after (by omega) t4 (by omega)
                  have hcon : seg enc top'.content top'.after = tlv 2 (intContents a) ++ tlv 2 (intContents b) := by
                    rw [seg_append enc top'.content m1.after top'.after (by omega) (by omega) (by omega), sa,
                      show top'.after = m2.after by omega, sb]
                  rw [hcon] at hlen
                  rw [← seg_all enc, seg_append enc 1 top'.content (enc.length + 1) (Nat.le_refl _) (by omega)
                    (by omega), hs, ← hbound, hcon, ← hlen]
                  unfold seqOfTwoIntegers tlv
                  rw [identifier_values.1, identifier_values.2]
                · exact absurd htop (by simp)
            · exact absurd h (by simp)
          · exact absurd h (by simp)

theorem valueBytes_pre (pre c post : List Nat) (item : DerItem) (h1 : item.content = pre.length + 1)
    (h2 : item.after = pre.length + 1 + c.length) : valueBytes (pre ++ c ++ post) item = some c := by
  rw [valueBytes_seg _ item (by omega) (by omega) (by simp; omega), h1, h2]
  unfold seg
  rw [show pre.length + 1 + c.length - (pre.length + 1) = c.length by omega,
    show pre.length + 1 - 1 = pre.length by omega, List.append_assoc, List.drop_left, List.take_left]

theorem derLength_ne_nil (L : Nat) : 0 < (derLength L).length := by
  unfold derLength; split <;> simp

/-- Completeness: the DER encoding of two nonnegative INTEGERs (of at most
`MAX_LENGTH` octets, the bound of every Brava list) is accepted, with the
minimal octets of the two values. -/
theorem derPair_complete (a b : Nat) (fits : (seqOfTwoIntegers a b).length ≤ MAX_LENGTH) :
    derPair (seqOfTwoIntegers a b) = some (minimalOctets a, minimalOctets b) := by
  -- the pieces
  have n1 := intContents_ne_nil a
  have n2 := intContents_ne_nil b
  have hC : seqOfTwoIntegers a b = [] ++ (48 :: derLength (tlv 2 (intContents a) ++ tlv 2 (intContents b)).length ++
      (tlv 2 (intContents a) ++ tlv 2 (intContents b))) ++ [] := by
    unfold seqOfTwoIntegers; rw [identifier_values.1, identifier_values.2]; simp [tlv]
  generalize hc1 : intContents a = c1 at hC n1
  generalize hc2 : intContents b = c2 at hC n2
  generalize hC' : seqOfTwoIntegers a b = enc at hC fits
  have l1 := tlv_length 2 c1
  have l2 := tlv_length 2 c2
  have lenc : enc.length = 1 + (derLength (tlv 2 c1 ++ tlv 2 c2).length).length + (tlv 2 c1).length +
      (tlv 2 c2).length := by rw [hC]; simp; omega
  have p1 : 0 < c1.length := List.length_pos_iff.mpr n1
  have p2 : 0 < c2.length := List.length_pos_iff.mpr n2
  unfold MAX_LENGTH at fits
  have hDl : (derLength ((tlv 2 c1).length + (tlv 2 c2).length)).length =
      (derLength (tlv 2 c1 ++ tlv 2 c2).length).length := by rw [List.length_append]
  -- the top item
  have htop := readItem_complete [] [] (tlv 2 c1 ++ tlv 2 c2) 48 1 (enc.length + 1) rfl
    (by simp; omega) (by rw [← hC]; omega) (by rw [← hC]; unfold MAX_LENGTH; omega) (by decide) (by decide)
    (by simp; omega)
  rw [← hC] at htop
  have hread : readDer enc = some ⟨readTagClass 48, 48 &&& LOW_TAG_MASK, constructedOf 48, 1,
      1 + 1 + (derLength (tlv 2 c1 ++ tlv 2 c2).length).length,
      1 + 1 + (derLength (tlv 2 c1 ++ tlv 2 c2).length).length + (tlv 2 c1 ++ tlv 2 c2).length⟩ := by
    simp only [readDer]; rw [htop]; dsimp only; rw [if_pos (by simp; omega)]
  generalize hT : (⟨readTagClass 48, 48 &&& LOW_TAG_MASK, constructedOf 48, 1,
      1 + 1 + (derLength (tlv 2 c1 ++ tlv 2 c2).length).length,
      1 + 1 + (derLength (tlv 2 c1 ++ tlv 2 c2).length).length + (tlv 2 c1 ++ tlv 2 c2).length⟩ : DerItem) = top
    at hread
  -- the first member
  have e1 : enc = (48 :: derLength (tlv 2 c1 ++ tlv 2 c2).length) ++ (2 :: derLength c1.length ++ c1) ++ tlv 2 c2 := by
    rw [hC]; simp [tlv]
  have hm1 := readItem_complete (48 :: derLength (tlv 2 c1 ++ tlv 2 c2).length) (tlv 2 c2) c1 2 top.content
    top.after (by rw [← hT]; simp; omega) (by rw [← hT]; simp; omega) (by rw [← e1]; rw [← hT]; simp; omega)
    (by rw [← e1]; unfold MAX_LENGTH; omega) (by decide) (by decide) (by omega)
  rw [← e1] at hm1
  generalize hM1 : (⟨readTagClass 2, 2 &&& LOW_TAG_MASK, constructedOf 2, top.content,
      top.content + 1 + (derLength c1.length).length, top.content + 1 + (derLength c1.length).length + c1.length⟩ :
      DerItem) = m1 at hm1
  -- the second member
  have e2 : enc = (48 :: derLength (tlv 2 c1 ++ tlv 2 c2).length ++ tlv 2 c1) ++ (2 :: derLength c2.length ++ c2) ++ [] := by
    rw [hC]; simp [tlv]
  have hm2 := readItem_complete (48 :: derLength (tlv 2 c1 ++ tlv 2 c2).length ++ tlv 2 c1) [] c2 2 m1.after
    top.after (by rw [← hM1, ← hT]; simp; omega) (by rw [← hM1, ← hT]; simp; omega)
    (by rw [← e2]; rw [← hT]; simp; omega)
    (by rw [← e2]; unfold MAX_LENGTH; omega) (by decide) (by decide) (by omega)
  rw [← e2] at hm2
  generalize hM2 : (⟨readTagClass 2, 2 &&& LOW_TAG_MASK, constructedOf 2, m1.after,
      m1.after + 1 + (derLength c2.length).length, m1.after + 1 + (derLength c2.length).length + c2.length⟩ :
      DerItem) = m2 at hm2
  -- children
  have hch : children enc top = some [m1, m2] := by
    unfold children boundedChildren
    rw [if_neg (by rw [← hT]; simp; refine ⟨by decide, by omega⟩)]
    rw [childrenLoop_unfold, if_pos (by rw [← hT]; simp; omega), if_neg (by simp [MAX_LENGTH]), hm1]
    dsimp only
    rw [childrenLoop_unfold, if_pos (by rw [← hM1, ← hT]; simp; omega), if_neg (by simp [MAX_LENGTH]), hm2]
    dsimp only
    rw [childrenLoop_unfold, if_neg (by rw [← hM2, ← hM1, ← hT]; simp; omega)]
    rfl
  -- the two integers
  have hA : unsignedInteger enc m1 = some (minimalOctets a) := by
    rw [unsignedInteger_eq, if_neg (by rw [← hM1]; simp [universal]; decide)]
    have := valueBytes_pre (48 :: derLength (tlv 2 c1 ++ tlv 2 c2).length ++ [2] ++ derLength c1.length) c1 (tlv 2 c2)
      m1 (by rw [← hM1, ← hT]; simp; omega) (by rw [← hM1, ← hT]; simp; omega)
    rw [show 48 :: derLength (tlv 2 c1 ++ tlv 2 c2).length ++ [2] ++ derLength c1.length ++ c1 ++ tlv 2 c2 = enc by
      rw [e1]; simp] at this
    rw [this, Option.bind_some, ← hc1, uCore_complete]
  have hB : unsignedInteger enc m2 = some (minimalOctets b) := by
    rw [unsignedInteger_eq, if_neg (by rw [← hM2]; simp [universal]; decide)]
    have := valueBytes_pre (48 :: derLength (tlv 2 c1 ++ tlv 2 c2).length ++ tlv 2 c1 ++ [2] ++ derLength c2.length) c2 []
      m2 (by rw [← hM2, ← hM1, ← hT]; simp; omega) (by rw [← hM2, ← hM1, ← hT]; simp; omega)
    rw [show 48 :: derLength (tlv 2 c1 ++ tlv 2 c2).length ++ tlv 2 c1 ++ [2] ++ derLength c2.length ++ c2 ++ [] = enc by
      rw [e2]; simp] at this
    rw [this, Option.bind_some, ← hc2, uCore_complete]
  -- the prefix
  unfold derPair
  rw [hread]; dsimp only
  rw [if_neg (by rw [← hT]; simp [universal]; decide), hch]; dsimp only
  rw [if_neg (by simp [FIELDS])]
  simp only [FIELDS, List.getElem?_cons_zero, Nat.add_one_sub_one, List.getElem?_cons_succ]
  rw [hA, hB]

/-- (a) The common prefix of `rsa_public_key` and `verify_ecdsa_sha256`:
on an octet string of at most `MAX_LENGTH` octets it succeeds with `(A, B)`
exactly when the input is the DER encoding of SEQUENCE { INTEGER a,
INTEGER b } with `a, b ≥ 0`, and then `A`, `B` are the minimal big-endian
octets of `a`, `b` (`[0]` for zero). -/
theorem derPair_iff (enc A B : List Nat) (octets : ∀ o ∈ enc, o < 256) (fits : enc.length ≤ MAX_LENGTH) :
    derPair enc = some (A, B) ↔
      ∃ a b : Nat, enc = seqOfTwoIntegers a b ∧ A = minimalOctets a ∧ B = minimalOctets b := by
  constructor
  · exact derPair_sound enc A B octets
  · rintro ⟨a, b, rfl, rfl, rfl⟩
    exact derPair_complete a b fits

theorem derPair_none_iff (enc : List Nat) (octets : ∀ o ∈ enc, o < 256) (fits : enc.length ≤ MAX_LENGTH) :
    derPair enc = none ↔ ∀ a b : Nat, enc ≠ seqOfTwoIntegers a b := by
  constructor
  · intro h a b he
    subst he
    rw [derPair_complete a b fits] at h
    exact absurd h (by simp)
  · intro h
    cases hd : derPair enc with
    | none => rfl
    | some p =>
      obtain ⟨a, b, he, _, _⟩ := derPair_sound enc p.1 p.2 octets (by rw [hd])
      exact absurd he (h a b)

/-! ### Facts about the returned octets -/

theorem bytesValue_eq (l : List Nat) : bytesValue l = octetsValue l := by
  unfold bytesValue octetsValue
  congr 1; funext v o; rw [Nat.mul_comm]

theorem minimalOctets_octets (a : Nat) : ∀ o ∈ minimalOctets a, o < 256 := by
  unfold minimalOctets; split
  · simp
  · exact natOctets_octets a

theorem minimalOctets_min (a : Nat) : (minimalOctets a).length ≤ 1 ∨ (minimalOctets a).headD 0 ≠ 0 := by
  unfold minimalOctets; split
  · left; simp
  · right
    have := natOctets_head a (by omega)
    cases hn : natOctets a with
    | nil => exact absurd hn (natOctets_ne_nil a (by omega))
    | cons o os => rw [hn] at this; simpa using this

theorem minimalOctets_value (a : Nat) : bytesValue (minimalOctets a) = a := by
  rw [bytesValue_eq]; unfold minimalOctets; split
  · rename_i h; subst h; rfl
  · exact octetsValue_natOctets a

theorem minimalOctets_length (a k : Nat) (hk : 0 < k) (h : a < 256 ^ k) : (minimalOctets a).length ≤ k := by
  unfold minimalOctets; split
  · simp; omega
  · exact natOctets_length_le k a h

theorem intContents_length (a : Nat) : (intContents a).length ≤ (natOctets a).length + 1 := by
  unfold intContents; split
  · simp
  · rename_i o os h; rw [h]; split <;> simp

theorem seqOfTwoIntegers_length (a b : Nat) (ha : a < 256 ^ 1024) (hb : b < 256 ^ 1024) :
    (seqOfTwoIntegers a b).length ≤ 4200 := by
  have la := Nat.le_trans (intContents_length a) (Nat.add_le_add_right (natOctets_length_le 1024 a ha) 1)
  have lb := Nat.le_trans (intContents_length b) (Nat.add_le_add_right (natOctets_length_le 1024 b hb) 1)
  have da := derLength_length (intContents a).length (by omega)
  have db := derLength_length (intContents b).length (by omega)
  have hC : (tlv (identifierOctet 0 false INTEGER_TAG) (intContents a) ++
      tlv (identifierOctet 0 false INTEGER_TAG) (intContents b)).length ≤ 2100 := by
    simp only [List.length_append, tlv_length]; omega
  have dC := derLength_length _ (show (tlv (identifierOctet 0 false INTEGER_TAG) (intContents a) ++
      tlv (identifierOctet 0 false INTEGER_TAG) (intContents b)).length < 2 ^ 32 by omega)
  unfold seqOfTwoIntegers
  rw [tlv_length]; omega

/-! ### (b) `rsa_public_key` -/

/-- `rsa_public_key(encoded)`: the DER prefix, then the key checks of
`RsaImpl.rsaKey` (which begin with the source's
`count(exponent) == 0 or count(modulus) == 0`). -/
def rsaPublicKey (encoded : List Nat) : Option RsaImpl.Key :=
  match derPair encoded with
  | none => none
  | some (modulus, exponent) => RsaImpl.rsaKey modulus exponent

theorem pow_8192 : (2 : Nat) ^ 8192 = 256 ^ 1024 := by
  rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]

/-- (b) `rsa_public_key` accepts exactly the DER encodings of an RFC 8017
`RSAPublicKey` SEQUENCE { modulus INTEGER, publicExponent INTEGER } in the
TLS profile, for every octet string. -/
theorem rsaPublicKey_spec (enc : List Nat) (octets : ∀ o ∈ enc, o < 256) :
    (rsaPublicKey enc).isSome ↔ ∃ n e : Nat, enc = seqOfTwoIntegers n e ∧ RsaSpec.ProfileKey ⟨n, e⟩ := by
  unfold rsaPublicKey
  constructor
  · intro h
    cases hd : derPair enc with
    | none => rw [hd] at h; exact absurd h (by simp)
    | some p =>
      obtain ⟨M, E⟩ := p
      rw [hd] at h
      obtain ⟨n, e, he, rfl, rfl⟩ := derPair_sound enc M E octets hd
      refine ⟨n, e, he, ?_⟩
      have := (RsaProof.rsaKey_spec _ _ (minimalOctets_octets n) (minimalOctets_octets e) (minimalOctets_min n)
        (minimalOctets_min e)).mp h
      rwa [minimalOctets_value, minimalOctets_value] at this
  · rintro ⟨n, e, rfl, hp⟩
    have hn : n < 256 ^ 1024 := by rw [← pow_8192]; exact hp.2.1
    have he : e < 256 ^ 1024 := Nat.lt_trans hp.2.2.2.2.1 hn
    have fits : (seqOfTwoIntegers n e).length ≤ MAX_LENGTH := by
      have := seqOfTwoIntegers_length n e hn he; unfold MAX_LENGTH; omega
    rw [derPair_complete n e fits]
    dsimp only
    rw [RsaProof.rsaKey_spec _ _ (minimalOctets_octets n) (minimalOctets_octets e) (minimalOctets_min n)
      (minimalOctets_min e), minimalOctets_value, minimalOctets_value]
    exact hp

/-! ### (c) `verify_ecdsa_sha256` -/

/-- (c) The DER part of `verify_ecdsa_sha256` (`raw_r`, `raw_s` =
`derPair signature`), for an `ECDSA-Sig-Value` SEQUENCE { r INTEGER,
s INTEGER } (RFC 5480): on a signature of at most `MAX_LENGTH` octets it
succeeds exactly on the DER encodings of two nonnegative integers, and
returns their minimal octets, whose values are `r` and `s`. -/
theorem ecdsaSignature_spec (sig : List Nat) (octets : ∀ o ∈ sig, o < 256) (fits : sig.length ≤ MAX_LENGTH) :
    (derPair sig = none ↔ ∀ r s : Nat, sig ≠ seqOfTwoIntegers r s) ∧
    (∀ r s : Nat, sig = seqOfTwoIntegers r s → derPair sig = some (minimalOctets r, minimalOctets s)) ∧
    (∀ R S : List Nat, derPair sig = some (R, S) →
      ∃ r s : Nat, sig = seqOfTwoIntegers r s ∧ R = minimalOctets r ∧ S = minimalOctets s ∧
        bytesValue R = r ∧ bytesValue S = s ∧ (∀ o ∈ R, o < 256) ∧ (∀ o ∈ S, o < 256) ∧
        (R.length ≤ 1 ∨ R.headD 0 ≠ 0) ∧ (S.length ≤ 1 ∨ S.headD 0 ≠ 0)) := by
  refine ⟨derPair_none_iff sig octets fits, ?_, ?_⟩
  · rintro r s rfl; exact derPair_complete r s fits
  · intro R S h
    obtain ⟨r, s, he, rfl, rfl⟩ := derPair_sound sig R S octets h
    exact ⟨r, s, he, rfl, rfl, minimalOctets_value r, minimalOctets_value s, minimalOctets_octets r,
      minimalOctets_octets s, minimalOctets_min r, minimalOctets_min s⟩

#print axioms derPair_iff
#print axioms derPair_sound
#print axioms rsaPublicKey_spec
#print axioms ecdsaSignature_spec

end NetCrypto.DerProof
