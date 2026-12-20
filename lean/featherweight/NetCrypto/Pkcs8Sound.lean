import NetCrypto.Pkcs8Proof
/-!
Soundness of `read_pkcs8` (model `Pkcs8Impl`) against the profile
(`Pkcs8Spec`): whatever it accepts is one of the profile's DER encodings,
carrying the material it returns; with `Pkcs8Proof`'s completeness,
`readPkcs8_ok_iff`.
-/
namespace NetCrypto.Pkcs8Sound
open NetCrypto.DerSpec NetCrypto.DerImpl NetCrypto.DerProof NetCrypto.Pkcs8Impl NetCrypto.Pkcs8Spec
open NetCrypto.Pkcs8Proof

/-! ### Values -/

theorem integerOctets_some (b : List Nat) (it : DerItem) (v : List Nat) (h : integerOctets b it = some v) :
    universal it TAG_INTEGER false = true ∧ valueBytes b it = some v := by
  unfold integerOctets at h
  split at h
  · exact absurd h (by simp)
  · rename_i hu
    simp only [Bool.not_eq_true', Bool.not_eq_false] at hu
    refine ⟨hu, ?_⟩
    split at h
    · exact absurd h (by simp)
    · rename_i bytes hb
      rw [hb]
      split at h
      · exact absurd h (by simp)
      · split at h
        · split at h
          · split at h
            · exact absurd h (by simp)
            · exact h
          · exact absurd h (by simp)
        · exact h

theorem objectIdentifier_some (b : List Nat) (it : DerItem) (v : List Nat) (h : objectIdentifier b it = some v) :
    universal it TAG_OID false = true ∧ valueBytes b it = some v := by
  unfold objectIdentifier at h
  split at h
  · exact absurd h (by simp)
  · rename_i hu
    simp only [Bool.not_eq_true', Bool.not_eq_false] at hu
    refine ⟨hu, ?_⟩
    split at h
    · exact absurd h (by simp)
    · rename_i bytes hb
      rw [hb]
      split at h
      · exact absurd h (by simp)
      · split at h
        · exact absurd h (by simp)
        · split at h
          · exact h
          · exact absurd h (by simp)

theorem namedCurve_some (b : List Nat) (it : DerItem) (v : List Nat) (h : namedCurve b it = some v) :
    objectIdentifier b it = some v := by
  unfold namedCurve at h
  split at h
  · exact absurd h (by simp)
  · exact h

theorem right_cons (x : Nat) (l : List Nat) : right (x :: l) ((x :: l).length - 1) = l := by simp [right]

theorem bitString_some (b : List Nat) (it : DerItem) (bits : DerBits) (h : bitString b it = some bits)
    (h0 : bits.unused = 0) : universal it TAG_BIT_STRING false = true ∧ valueBytes b it = some (0 :: bits.octets) := by
  unfold bitString at h
  split at h
  · exact absurd h (by simp)
  · rename_i hu
    simp only [Bool.not_eq_true', Bool.not_eq_false] at hu
    refine ⟨hu, ?_⟩
    split at h
    · exact absurd h (by simp)
    · rename_i bytes hb
      rw [hb]
      split at h
      · exact absurd h (by simp)
      · rename_i first hfirst
        cases bytes with
        | nil => simp [getAt] at hfirst
        | cons x xs =>
          have hx : first = x := by simp [getAt] at hfirst; exact hfirst.symm
          subst hx
          split at h
          · exact absurd h (by simp)
          · dsimp only at h
            rw [right_cons] at h
            split at h
            · split at h
              · exact absurd h (by simp)
              · cases h; simp at h0; subst h0; rfl
            · split at h
              · exact absurd h (by simp)
              · split at h
                · exact absurd h (by simp)
                · cases h; simp at h0; subst h0; rfl

/-- A universal item: its octets. -/
theorem universal_seg (b : List Nat) (octets : ∀ o ∈ b, o < 256) (first limit : Nat) (it : DerItem)
    (hr : readItem b first limit = some it) (hf : 1 ≤ first) (t : Nat) (c : Bool) (ht : t < 31)
    (hu : universal it t c = true) (v : List Nat) (hv : valueBytes b it = some v) :
    first < it.after ∧ it.after ≤ limit ∧ limit ≤ b.length + 1 ∧ it.first = first ∧
      seg b first it.after = tlv ((if c then 32 else 0) + t) v := by
  obtain ⟨hk, htg, hc⟩ := (universal_iff _ _ _).mp hu
  obtain ⟨e1, e2, e3, e4, e5, _, hs, hval⟩ := read_seg b octets first limit it hr (by rw [htg]; exact ht) hf
  rw [hval] at hv; cases hv
  refine ⟨by omega, e4, e5, e1, ?_⟩
  rw [hs, hk, htg, hc]; simp [classCode]

/-- A context-specific constructed item: its octets. -/
theorem context_seg (b : List Nat) (octets : ∀ o ∈ b, o < 256) (first limit : Nat) (it : DerItem)
    (hr : readItem b first limit = some it) (hf : 1 ≤ first) (hk : it.kind = .contextTag)
    (hc : it.constructed = true) (ht : it.tag < 31) :
    first < it.content ∧ it.content ≤ it.after ∧ it.after ≤ limit ∧ limit ≤ b.length + 1 ∧ it.first = first ∧
      seg b first it.after = tlv (160 + it.tag) (seg b it.content it.after) := by
  obtain ⟨e1, e2, e3, e4, e5, _, hs, _⟩ := read_seg b octets first limit it hr ht hf
  refine ⟨e2, e3, e4, e5, e1, ?_⟩
  rw [hs, hk, hc]; simp [classCode]

theorem seg_octets (b : List Nat) (octets : ∀ o ∈ b, o < 256) (x y : Nat) : ∀ o ∈ seg b x y, o < 256 :=
  fun o ho => octets o (mem_seg b x y o ho)

/-! ### `key_algorithm` -/

theorem keyAlgorithm_sound (b : List Nat) (octets : ∀ o ∈ b, o < 256) (first limit : Nat) (it : DerItem)
    (hr : readItem b first limit = some it) (hf : 1 ≤ first) (a : KeyAlgorithm) (ha : keyAlgorithm b it = some a) :
    first < it.after ∧ it.after ≤ limit ∧ limit ≤ b.length + 1 ∧ it.first = first ∧
      (a = .p256 → seg b first it.after = ecAlgorithm) ∧ (a = .ed25519 → seg b first it.after = edAlgorithm) := by
  unfold keyAlgorithm at ha
  split at ha
  · exact absurd ha (by simp)
  rename_i hu
  simp only [Bool.not_eq_true', Bool.not_eq_false] at hu
  obtain ⟨hk, htg, hcn⟩ := (universal_iff _ _ _).mp hu
  obtain ⟨e1, e2, e3, e4, e5, _, hs, _⟩ := read_seg b octets first limit it hr (by rw [htg]; decide) hf
  have htop : seg b first it.after = tlv 48 (seg b it.content it.after) := by
    rw [hs, hk, hcn, htg]; simp [classCode, TAG_SEQUENCE]
  refine ⟨by omega, e4, e5, e1, ?_⟩
  split at ha
  · exact absurd ha (by simp)
  rename_i parts hp
  obtain ⟨_, _, hch, hlen⟩ := boundedChildren_chain b it _ parts hp
  match parts, hch, hlen, ha with
  | [], _, _, ha => simp at ha
  | [p1], hch, _, ha =>
    simp only [Chain] at hch
    obtain ⟨h1, hend⟩ := hch
    simp only [List.length_cons, List.length_nil, List.getElem?_cons_zero] at ha
    cases ho : objectIdentifier b p1 with
    | none => simp [ho] at ha
    | some oid =>
      simp only [ho] at ha
      obtain ⟨u1, v1⟩ := objectIdentifier_some b p1 oid ho
      obtain ⟨_, a2, _, _, s1⟩ :=
        universal_seg b octets it.content it.after p1 h1 (by omega) 6 false (by decide) u1 oid v1
      have hcon : seg b it.content it.after = tlv 6 oid := by rw [show it.after = p1.after by omega]; exact s1
      by_cases hed : oid = OID_ED25519
      · subst hed
        simp at ha; subst ha
        refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
        rw [htop, hcon]; rfl
      · by_cases hec : oid = OID_EC_PUBLIC_KEY
        · subst hec
          simp [OID_EC_PUBLIC_KEY, OID_ED25519, ALGORITHM_FIELDS] at ha
        · simp [hed, hec] at ha; subst ha
          exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  | [p1, p2], hch, _, ha =>
    simp only [Chain] at hch
    obtain ⟨h1, h2, hend⟩ := hch
    simp only [List.length_cons, List.length_nil, List.getElem?_cons_zero] at ha
    cases ho : objectIdentifier b p1 with
    | none => simp [ho] at ha
    | some oid =>
      simp only [ho] at ha
      obtain ⟨u1, v1⟩ := objectIdentifier_some b p1 oid ho
      obtain ⟨_, a1, _, f1, s1⟩ :=
        universal_seg b octets it.content it.after p1 h1 (by omega) 6 false (by decide) u1 oid v1
      by_cases hed : oid = OID_ED25519
      · subst hed
        simp at ha
      · by_cases hec : oid = OID_EC_PUBLIC_KEY
        · subst hec
          simp [OID_EC_PUBLIC_KEY, OID_ED25519, ALGORITHM_FIELDS] at ha
          cases hn : namedCurve b p2 with
          | none =>
            simp [hn] at ha; subst ha
            exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
          | some curve =>
            simp only [hn] at ha
            by_cases hcv : curve = OID_SECP256R1
            · subst hcv
              simp at ha; subst ha
              refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
              obtain ⟨u2, v2⟩ := objectIdentifier_some b p2 _ (namedCurve_some b p2 _ hn)
              obtain ⟨_, a2, _, f2, s2⟩ :=
                universal_seg b octets p1.after it.after p2 h2 (by omega) 6 false (by decide) u2 _ v2
              have hcon : seg b it.content it.after = tlv 6 OID_EC_PUBLIC_KEY ++ tlv 6 OID_SECP256R1 := by
                rw [seg_append b it.content p1.after it.after (by omega) (by omega) (by omega), s1,
                  show it.after = p2.after by omega, s2]
                rfl
              rw [htop, hcon]; rfl
            · simp [hcv] at ha; subst ha
              exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
        · simp [hed, hec] at ha; subst ha
          exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  | _ :: _ :: _ :: _, _, hlen, _ => simp [ALGORITHM_FIELDS] at hlen

/-! ### The private key -/

theorem readDer_some (b : List Nat) (it : DerItem) (h : readDer b = some it) :
    readItem b 1 (b.length + 1) = some it ∧ it.after = b.length + 1 := by
  simp only [readDer] at h
  split at h
  · exact absurd h (by simp)
  · rename_i item hi
    split at h
    · cases h; exact ⟨hi, by assumption⟩
    · exact absurd h (by simp)

theorem mem_tlv (i : Nat) (v : List Nat) (o : Nat) (h : o ∈ v) : o ∈ tlv i v := by
  unfold tlv; simp [h]

theorem ed25519Key_sound (po : List Nat) (octets : ∀ o ∈ po, o < 256) (m : Material) (h : ed25519Key po = .ok m) :
    m.kind = .ed25519 ∧ m.publicKey = none ∧ po = tlv 4 m.secret ∧ m.secret.length = 32 ∧ Octets m.secret := by
  unfold ed25519Key at h
  split at h
  · exact absurd h (by simp)
  rename_i inner hi
  obtain ⟨hr, hafter⟩ := readDer_some po inner hi
  split at h
  · exact absurd h (by simp)
  rename_i hu
  simp only [Bool.not_eq_true', Bool.not_eq_false] at hu
  split at h
  · exact absurd h (by simp)
  rename_i seed hseed
  split at h
  · exact absurd h (by simp)
  rename_i hlen
  cases h
  obtain ⟨_, _, _, _, hs⟩ := universal_seg po octets 1 _ inner hr (Nat.le_refl _) 4 false (by decide) hu seed hseed
  rw [hafter, seg_all] at hs
  refine ⟨rfl, rfl, hs, by simpa [PRIVATE_KEY_OCTETS] using hlen, ?_⟩
  intro o ho
  exact octets o (by rw [hs]; exact mem_tlv _ _ _ ho)

theorem p256Step_error (po : List Nat) (e : Failure) (parts : List DerItem) :
    parts.foldl (p256Step po) (.error e) = .error e := by
  induction parts with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons]; exact ih

theorem p256Step_sound (po : List Nat) (octets : ∀ o ∈ po, o < 256) (first limit : Nat) (part : DerItem)
    (hr : readItem po first limit = some part) (hf : 1 ≤ first) (t t' : Nat) (pk pk' : Option (List Nat))
    (h : p256Step po (.ok (t, pk)) part = .ok (t', pk')) :
    first < part.after ∧ part.after ≤ limit ∧ part.first = first ∧
      ((t = 0 ∧ t' = 1 ∧ pk' = pk ∧ seg po first part.after = ecParameters true) ∨
       (t ≤ 1 ∧ t' = 2 ∧ pk' ≠ none ∧ PointShape pk' ∧ seg po first part.after = ecPublic pk')) := by
  unfold p256Step at h
  simp only at h
  split at h
  · exact absurd h (by simp)
  rename_i hcond
  simp only [ne_eq, Bool.not_eq_true', not_or, Decidable.not_not, Bool.not_eq_false, Nat.not_lt] at hcond
  obtain ⟨hk, hc, htle⟩ := hcond
  split at h
  · exact absurd h (by simp)
  rename_i wrapped hw
  obtain ⟨_, _, hch, hwl⟩ := boundedChildren_chain po part 1 wrapped hw
  split at h
  · exact absurd h (by simp)
  rename_i hw1
  match wrapped, hch, hw1, h with
  | [c], hch, _, h =>
    simp only [Chain] at hch
    obtain ⟨hcr, hend⟩ := hch
    simp only [List.getElem?_cons_zero] at h
    by_cases h0 : part.tag = 0
    · rw [if_pos h0] at h
      split at h
      · exact absurd h (by simp)
      rename_i curve hcurve
      split at h
      · exact absurd h (by simp)
      rename_i hcv
      simp only [Decidable.not_not] at hcv
      subst hcv
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨g1, g2, g3, g4, g5, g6⟩ := context_seg po octets first limit part hr hf hk hc (by omega)
      obtain ⟨u, v⟩ := objectIdentifier_some po c _ (namedCurve_some po c _ hcurve)
      obtain ⟨_, a2, _, _, s2⟩ := universal_seg po octets part.content part.after c hcr (by omega) 6 false (by decide) u _ v
      refine ⟨by omega, by omega, g5, Or.inl ⟨by omega, by omega, rfl, ?_⟩⟩
      rw [g6, show part.after = c.after by omega, s2, h0]; rfl
    · rw [if_neg h0] at h
      by_cases h1 : part.tag = 1
      · rw [if_pos h1] at h
        split at h
        · exact absurd h (by simp)
        rename_i bits hbits
        split at h
        · exact absurd h (by simp)
        rename_i hshape
        simp only [not_or, Decidable.not_not] at hshape
        obtain ⟨hu0, hlen⟩ := hshape
        split at h
        · exact absurd h (by simp)
        rename_i head hhead
        split at h
        · exact absurd h (by simp)
        rename_i hh4
        simp only [Decidable.not_not] at hh4
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨g1, g2, g3, g4, g5, g6⟩ := context_seg po octets first limit part hr hf hk hc (by omega)
        obtain ⟨u, v⟩ := bitString_some po c bits hbits hu0
        obtain ⟨_, a2, _, _, s2⟩ :=
          universal_seg po octets part.content part.after c hcr (by omega) 3 false (by decide) u _ v
        have hseg : seg po first part.after = ecPublic (some bits.octets) := by
          rw [g6, show part.after = c.after by omega, s2, h1]; rfl
        refine ⟨by omega, by omega, g5, Or.inr ⟨by omega, by omega, by simp, ⟨by simpa [P256_POINT_OCTETS] using hlen, ?_, ?_⟩, hseg⟩⟩
        · cases hb : bits.octets with
          | nil => rw [hb] at hhead; simp [getAt] at hhead
          | cons x xs => rw [hb] at hhead; simp [getAt] at hhead; subst hhead; simp [hh4, UNCOMPRESSED]
        · intro o ho
          exact octets o (mem_seg po first part.after o (by rw [hseg]; simp [ecPublic, tlv, ho]))
      · rw [if_neg h1] at h
        exact absurd h (by simp)

theorem p256Key_sound (po : List Nat) (octets : ∀ o ∈ po, o < 256) (m : Material) (h : p256Key po = .ok m) :
    m.kind = .p256 ∧ m.secret.length = 32 ∧ Octets m.secret ∧ PointShape m.publicKey ∧
      ∃ params, po = ecPrivateKey m.secret params m.publicKey := by
  unfold p256Key at h
  split at h
  · exact absurd h (by simp)
  rename_i inner hi
  obtain ⟨hr, hafter⟩ := readDer_some po inner hi
  split at h
  · exact absurd h (by simp)
  rename_i hu
  simp only [Bool.not_eq_true', Bool.not_eq_false] at hu
  obtain ⟨hk, htg, hcn⟩ := (universal_iff _ _ _).mp hu
  obtain ⟨e1, e2, e3, e4, e5, _, hs, _⟩ := read_seg po octets 1 _ inner hr (by rw [htg]; decide) (Nat.le_refl _)
  have htop : po = tlv 48 (seg po inner.content inner.after) := by
    conv => lhs; rw [← seg_all po]
    rw [← hafter, hs, hk, hcn, htg]; simp [classCode, TAG_SEQUENCE]
  split at h
  · exact absurd h (by simp)
  rename_i parts hp
  obtain ⟨_, _, hch, hlen⟩ := boundedChildren_chain po inner _ parts hp
  split at h
  · exact absurd h (by simp)
  rename_i hge
  match parts, hch, hlen, hge, h with
  | m1 :: m2 :: rest, hch, hlen, _, h =>
    simp only [Chain] at hch
    obtain ⟨h1, h2, hrest⟩ := hch
    simp only [EC_KEY_FIELDS, List.getElem?_cons_zero, Nat.add_one_sub_one, List.getElem?_cons_succ,
      List.drop_succ_cons, List.drop_zero] at h
    cases hv : integerOctets po m1 with
    | none => simp [hv] at h
    | some v =>
      by_cases hu2 : universal m2 TAG_OCTET_STRING false = true
      · cases hsc : valueBytes po m2 with
        | none => simp [hv, hu2, hsc] at h
        | some sc =>
          simp only [hv, hu2, hsc, if_true] at h
          split at h
          · exact absurd h (by simp)
          rename_i hok
          simp only [EC_KEY_VERSION, PRIVATE_KEY_OCTETS, not_or, Decidable.not_not] at hok
          obtain ⟨rfl, hsl⟩ := hok
          obtain ⟨uv, vv⟩ := integerOctets_some po m1 _ hv
          obtain ⟨b1, c1, _, f1, s1⟩ := universal_seg po octets _ _ m1 h1 (by omega) 2 false (by decide) uv _ vv
          obtain ⟨b2, c2, _, f2, s2⟩ := universal_seg po octets _ _ m2 h2 (by omega) 4 false (by decide) hu2 _ hsc
          have hso : Octets sc := fun o ho => octets o (mem_seg po m1.after m2.after o (by rw [s2]; exact mem_tlv _ _ _ ho))
          have hpre : seg po inner.content m2.after = tlv 2 [1] ++ tlv 4 sc := by
            rw [seg_append po inner.content m1.after m2.after (by omega) (by omega) (by omega), s1, s2]; rfl
          split at h
          · exact absurd h (by simp)
          rename_i tag pk hfold
          cases h
          refine ⟨rfl, hsl, hso, ?_⟩
          match rest, hrest, hlen, hfold with
          | [], hrest, _, hfold =>
            simp only [Chain] at hrest
            simp only [List.foldl_nil, Except.ok.injEq, Prod.mk.injEq] at hfold
            obtain ⟨_, rfl⟩ := hfold
            refine ⟨trivial, false, ?_⟩
            rw [htop, show inner.after = m2.after by omega, hpre]; simp [ecPrivateKey, ecParameters, ecPublic]
          | [m3], hrest, _, hfold =>
            simp only [Chain] at hrest
            obtain ⟨h3, hend⟩ := hrest
            simp only [List.foldl_cons, List.foldl_nil] at hfold
            obtain ⟨_, c3, f3, hcase⟩ := p256Step_sound po octets _ _ m3 h3 (by omega) _ _ _ _ hfold
            rcases hcase with ⟨_, _, rfl, s3⟩ | ⟨_, _, _, hps, s3⟩
            · refine ⟨trivial, true, ?_⟩
              rw [htop, show inner.after = m3.after by omega,
                seg_append po inner.content m2.after m3.after (by omega) (by omega) (by omega), hpre, s3]
              simp [ecPrivateKey, ecPublic]
            · refine ⟨hps, false, ?_⟩
              rw [htop, show inner.after = m3.after by omega,
                seg_append po inner.content m2.after m3.after (by omega) (by omega) (by omega), hpre, s3]
              simp [ecPrivateKey, ecParameters]
          | [m3, m4], hrest, _, hfold =>
            simp only [Chain] at hrest
            obtain ⟨h3, h4, hend⟩ := hrest
            simp only [List.foldl_cons, List.foldl_nil] at hfold
            cases h3s : p256Step po (.ok (EC_PARAMETERS_TAG, none)) m3 with
            | error e => rw [h3s] at hfold; simp [p256Step] at hfold
            | ok st =>
              obtain ⟨t3, pk3⟩ := st
              rw [h3s] at hfold
              obtain ⟨_, c3, f3, hcase3⟩ := p256Step_sound po octets _ _ m3 h3 (by omega) _ _ _ _ h3s
              obtain ⟨_, c4, f4, hcase4⟩ := p256Step_sound po octets _ _ m4 h4 (by omega) _ _ _ _ hfold
              rcases hcase3 with ⟨_, rfl, rfl, s3⟩ | ⟨_, rfl, _, _, _⟩
              · rcases hcase4 with ⟨h10, _⟩ | ⟨_, _, _, hps, s4⟩
                · exact absurd h10 (by decide)
                · refine ⟨hps, true, ?_⟩
                  rw [htop, show inner.after = m4.after by omega,
                    seg_append po inner.content m3.after m4.after (by omega) (by omega) (by omega),
                    seg_append po inner.content m2.after m3.after (by omega) (by omega) (by omega), hpre, s3, s4]
                  simp [ecPrivateKey]
              · rcases hcase4 with ⟨h20, _⟩ | ⟨h21, _⟩
                · exact absurd h20 (by decide)
                · exact absurd h21 (by decide)
          | _ :: _ :: _ :: _, _, hlen, _ => simp [MAX_EC_KEY_FIELDS] at hlen
      · simp [hv, hu2] at h
  | [], _, _, hge, _ => simp [EC_KEY_FIELDS] at hge
  | [_], _, _, hge, _ => simp [EC_KEY_FIELDS] at hge

/-! ### `read_pkcs8` -/

theorem readPkcs8_sound (der : List Nat) (octets : ∀ o ∈ der, o < 256) (m : Material) (h : readPkcs8 der = .ok m) :
    Accepted der m := by
  unfold readPkcs8 at h
  split at h
  · exact absurd h (by simp)
  rename_i root hi
  obtain ⟨hr, hafter⟩ := readDer_some der root hi
  split at h
  · exact absurd h (by simp)
  rename_i hu
  simp only [Bool.not_eq_true', Bool.not_eq_false] at hu
  obtain ⟨hk, htg, hcn⟩ := (universal_iff _ _ _).mp hu
  obtain ⟨e1, e2, e3, e4, e5, _, hs, _⟩ := read_seg der octets 1 _ root hr (by rw [htg]; decide) (Nat.le_refl _)
  have htop : der = tlv 48 (seg der root.content root.after) := by
    conv => lhs; rw [← seg_all der]
    rw [← hafter, hs, hk, hcn, htg]; simp [classCode, TAG_SEQUENCE]
  split at h
  · exact absurd h (by simp)
  rename_i fields hf
  obtain ⟨_, _, hch, hlen⟩ := boundedChildren_chain der root _ fields hf
  split at h
  · exact absurd h (by simp)
  rename_i hge
  split at h
  · exfalso
    split at h
    · split at h <;> exact absurd h (by simp)
    · exact absurd h (by simp)
  rename_i hle
  match fields, hch, hge, hle, h with
  | [f1, f2, f3], hch, _, _, h =>
    simp only [Chain] at hch
    obtain ⟨h1, h2, h3, hend⟩ := hch
    simp only [KEY_FIELDS, List.getElem?_cons_zero, List.getElem?_cons_succ, Nat.add_one_sub_one] at h
    cases hv : integerOctets der f1 with
    | none => simp [hv] at h
    | some v =>
      cases ha : keyAlgorithm der f2 with
      | none => simp [hv, ha] at h
      | some a =>
        by_cases hu3 : universal f3 TAG_OCTET_STRING false = true
        · cases hp : valueBytes der f3 with
          | none => simp [hv, ha, hu3, hp] at h
          | some po =>
            simp only [hv, ha, hu3, hp, if_true] at h
            split at h
            · exact absurd h (by simp)
            rename_i hv0
            simp only [VERSION_ZERO, Decidable.not_not] at hv0
            subst hv0
            obtain ⟨uv, vv⟩ := integerOctets_some der f1 _ hv
            obtain ⟨b1, c1, _, g1, s1⟩ := universal_seg der octets _ _ f1 h1 (by omega) 2 false (by decide) uv _ vv
            obtain ⟨b2, c2, _, g2, s2a, s2b⟩ := keyAlgorithm_sound der octets _ _ f2 h2 (by omega) a ha
            obtain ⟨b3, c3, _, g3, s3⟩ := universal_seg der octets _ _ f3 h3 (by omega) 4 false (by decide) hu3 _ hp
            have hpo : ∀ o ∈ po, o < 256 :=
              fun o ho => octets o (mem_seg der f2.after f3.after o (by rw [s3]; exact mem_tlv _ _ _ ho))
            have hcon : seg der root.content root.after =
                tlv 2 [0] ++ seg der f1.after f2.after ++ tlv 4 po := by
              rw [show root.after = f3.after by omega,
                seg_append der root.content f2.after f3.after (by omega) (by omega) (by omega),
                seg_append der root.content f1.after f2.after (by omega) (by omega) (by omega), s1, s3]
              rfl
            cases a with
            | p256 =>
              obtain ⟨k1, k2, k3, k4, params, k5⟩ := p256Key_sound po hpo m h
              refine ⟨k3, k2, Or.inr ⟨k1, k4, params, ?_⟩⟩
              rw [htop, hcon, s2a rfl, k5]; rfl
            | ed25519 =>
              obtain ⟨k1, k2, k3, k4, k5⟩ := ed25519Key_sound po hpo m h
              refine ⟨k5, k4, Or.inl ⟨k1, k2, ?_⟩⟩
              rw [htop, hcon, s2b rfl, k3]; rfl
            | other => exact absurd h (by simp)
        · simp [hv, ha, hu3] at h
  | [], _, hge, _, _ => simp [KEY_FIELDS] at hge
  | [_], _, hge, _, _ => simp [KEY_FIELDS] at hge
  | [_, _], _, hge, _, _ => simp [KEY_FIELDS] at hge
  | _ :: _ :: _ :: _ :: _, _, _, hle, _ => simp [KEY_FIELDS] at hle

/-- `read_pkcs8` returns `Ok(m)` exactly when its input is the DER encoding of
a PKCS#8 key of the profile carrying `m` (for every octet string). -/
theorem readPkcs8_ok_iff (der : List Nat) (octets : ∀ o ∈ der, o < 256) (m : Material) :
    readPkcs8 der = .ok m ↔ Accepted der m := by
  constructor
  · exact readPkcs8_sound der octets m
  · rintro ⟨_, hs, ⟨hk, hpk, rfl⟩ | ⟨hk, hshape, params, rfl⟩⟩
    · obtain ⟨kind, secret, publicKey⟩ := m
      simp only at hk hpk hs ⊢
      subst hk; subst hpk
      exact ed25519_complete secret hs
    · obtain ⟨kind, secret, publicKey⟩ := m
      simp only at hk hshape hs ⊢
      subst hk
      exact p256_complete secret hs params publicKey hshape

end NetCrypto.Pkcs8Sound
