import NetCrypto.TlsClientAuthImpl
/-!
The certificate authentication of the TLS client (model `TlsClientAuthImpl`)
against R-17-NET-11 and R-17-NET-19:

* `certificateRequest_eq`: the CertificateRequest a link server sends is
  exactly the RFC 8446 4.3.2 message with an empty context and one
  extension, signature_algorithms, listing ecdsa_secp256r1_sha256 then
  ed25519;
* `requestedScheme_iff`, `requestedScheme_listed`: the server accepts a
  client CertificateVerify scheme exactly when its request lists it;
* `schemeList_encode`, `schemeList_some`: `scheme_list` reads a
  signature_algorithms value exactly when it is the encoding of a non-empty
  list of schemes, and reads that list;
* `requestedSchemes_some_iff`: the client's reading of a request is the
  scheme list of its first signature_algorithms extension;
* `clientScheme_some_iff`, `clientScheme_none_iff`: the client signs with
  its key's scheme when the request lists it, and with nothing otherwise;
* `clientVerifyContent_eq`, `clientVerifyContent_ne_server`: the content a
  client CertificateVerify signs is RFC 8446 4.4.3's, and it is never the
  content of a server CertificateVerify, whatever the two transcript hashes;
* `clientCertificateChain_*_iff`, `emptyClientCertificate_eq`: the server
  reads "no certificate" exactly from an empty context and an empty
  certificate_list, which is the body of the client's empty Certificate,
  and otherwise the chain decoder's result.
-/
namespace NetCrypto.TlsClientAuthProof
open NetCrypto.TlsServerHelloImpl NetCrypto.TlsClientAuthImpl

/-- The two-octet big-endian encoding of a wire word. -/
def word (w : Nat) : Bytes := [w / 256, w % 256]

/-- The encoding of a scheme list: its octet length, then each scheme. -/
def encodeSchemes (l : List Nat) : Bytes := word (2 * l.length) ++ l.flatMap word

/-! ### The CertificateRequest -/

theorem certificateRequest_eq :
    certificateRequest = some [13, 0, 0, 13, 0, 0, 10, 0, 13, 0, 6, 0, 4, 0x04, 0x03, 0x08, 0x07] := by
  decide

/-- The signature_algorithms value the request carries. -/
theorem certificateRequest_schemes :
    certificateRequest = some ([CERTIFICATE_REQUEST, 0, 0, 13, EMPTY_CONTEXT] ++ word 10 ++
      word SIGNATURE_ALGORITHMS_EXTENSION ++ word 6 ++ encodeSchemes [ECDSA_P256_SHA256, ED25519_SCHEME]) := by
  decide

theorem requestedScheme_iff (s : Nat) : requestedScheme s = true ↔ s = ECDSA_P256_SHA256 ∨ s = ED25519_SCHEME := by
  simp [requestedScheme]

theorem requestedScheme_listed (s : Nat) :
    requestedScheme s = true ↔ ∃ l, schemeList (encodeSchemes [ECDSA_P256_SHA256, ED25519_SCHEME]) = some l ∧ s ∈ l := by
  rw [requestedScheme_iff]
  constructor
  · intro h
    exact ⟨[ECDSA_P256_SHA256, ED25519_SCHEME], by decide, by simp [h]⟩
  · rintro ⟨l, hl, hs⟩
    have : l = [ECDSA_P256_SHA256, ED25519_SCHEME] := by
      have h2 : schemeList (encodeSchemes [ECDSA_P256_SHA256, ED25519_SCHEME]) =
          some [ECDSA_P256_SHA256, ED25519_SCHEME] := by decide
      rw [h2] at hl; exact (Option.some.inj hl).symm
    subst this
    simpa using hs

/-! ### `scheme_list` -/

theorem readWireWord_cons (a b : Nat) (rest : Bytes) : readWireWord (a :: b :: rest) 1 = some (a * 256 + b) := by
  simp [readWireWord, getAt, OCTET_RADIX]

theorem schemeLoop_flatMap (l : List Nat) (h : ∀ w ∈ l, w < 65536) :
    schemeLoop (l.flatMap word) = some l := by
  induction l with
  | nil => simp [schemeLoop]
  | cons w rest ih =>
    have hw : w < 65536 := h w (by simp)
    have hrest : schemeLoop (rest.flatMap word) = some rest := ih (fun x hx => h x (by simp [hx]))
    have hval : w / 256 * 256 + w % 256 = w := by omega
    simp [List.flatMap_cons, word, schemeLoop, readWireWord_cons, hrest, hval]

theorem flatMap_word_length (l : List Nat) : (l.flatMap word).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons w rest ih => simp only [List.flatMap_cons, List.length_append, ih]; simp [word]; omega

theorem schemeList_encode (l : List Nat) (hne : l ≠ []) (hw : ∀ w ∈ l, w < 65536) :
    schemeList (encodeSchemes l) = some l := by
  have hsize : (2 * l.length) / 256 * 256 + (2 * l.length) % 256 = 2 * l.length := by omega
  have hpos : l.length ≠ 0 := by simpa [List.length_eq_zero_iff] using hne
  have hflat := flatMap_word_length l
  have henc : encodeSchemes l = (2 * l.length) / 256 :: (2 * l.length) % 256 :: l.flatMap word := rfl
  rw [henc]
  simp only [schemeList, readWireWord_cons, hsize]
  simp only [WIRE_WORD_BYTES]
  have h1 : (2 * l.length = 0) = False := by simp; omega
  have h2 : (2 * l.length % 2 ≠ 0) = False := by simp
  have h3 : (((2 * l.length) / 256 :: (2 * l.length) % 256 :: l.flatMap word).length ≠ 2 * l.length + 2) = False := by
    simp only [List.length_cons, hflat]; simp
  simp only [h1, h2, h3, or_self, ↓reduceIte, List.drop_succ_cons, List.drop_zero]
  exact schemeLoop_flatMap l hw

theorem schemeLoop_some (rest : Bytes) (l : List Nat) (hb : ∀ x ∈ rest, x < 256) (he : rest.length % 2 = 0)
    (hs : schemeLoop rest = some l) : rest = l.flatMap word ∧ 2 * l.length = rest.length := by
  induction rest using schemeLoop.induct generalizing l with
  | case1 a b rest h => simp [readWireWord_cons] at h
  | case2 a b rest scheme h1 h2 ih => simp [schemeLoop, h1, h2] at hs
  | case3 a b rest scheme h1 more h2 ih =>
    simp only [schemeLoop, h1, h2] at hs
    rw [readWireWord_cons] at h1
    have ha : a < 256 := hb a (by simp)
    have hb' : b < 256 := hb b (by simp)
    obtain ⟨hrest, hlen⟩ := ih more (fun x hx => hb x (by simp [hx])) (by simp at he; omega) h2
    have hl : l = scheme :: more := (Option.some.inj hs).symm
    subst hl
    have hsch : scheme = a * 256 + b := (Option.some.inj h1).symm
    refine ⟨?_, ?_⟩
    · simp only [List.flatMap_cons, word, hsch, ← hrest]
      have h1' : (a * 256 + b) / 256 = a := by omega
      have h2' : (a * 256 + b) % 256 = b := by omega
      simp [h1', h2']
    · simp [← hlen]; omega
  | case4 t ht =>
    match t, ht with
    | [], _ => simp [schemeLoop] at hs; subst hs; simp
    | [x], _ => simp at he
    | a :: b :: r, ht => exact absurd rfl (ht a b r)

theorem schemeList_some (v : Bytes) (l : List Nat) (hb : ∀ x ∈ v, x < 256) (hs : schemeList v = some l) :
    l ≠ [] ∧ v = encodeSchemes l := by
  match v, hb, hs with
  | [], _, hs => simp [schemeList, readWireWord, getAt] at hs
  | [x], _, hs => simp [schemeList, readWireWord, getAt] at hs
  | a :: b :: rest, hb, hs =>
    simp only [schemeList, readWireWord_cons] at hs
    split at hs
    · simp at hs
    rename_i hcond
    simp only [not_or, Decidable.not_not, WIRE_WORD_BYTES, List.length_cons] at hcond
    obtain ⟨hz, hev, hlen⟩ := hcond
    simp only [WIRE_WORD_BYTES, List.drop_succ_cons, List.drop_zero] at hs
    have ha : a < 256 := hb a (by simp)
    have hb' : b < 256 := hb b (by simp)
    obtain ⟨hrest, hl⟩ := schemeLoop_some rest l (fun x hx => hb x (by simp [hx])) (by omega) hs
    refine ⟨?_, ?_⟩
    · intro h; subst h; simp at hl; omega
    · have h1' : (2 * l.length) / 256 = a := by omega
      have h2' : (2 * l.length) % 256 = b := by omega
      simp [encodeSchemes, word, h1', h2', ← hrest]

/-! ### `requested_schemes` -/

theorem firstSchemes_some_iff (exts : List TlsExtension) (l : List Nat) :
    firstSchemes exts = some l ↔
      ∃ pre e post, exts = pre ++ e :: post ∧ (∀ x ∈ pre, x.kind ≠ SIGNATURE_ALGORITHMS_EXTENSION) ∧
        e.kind = SIGNATURE_ALGORITHMS_EXTENSION ∧ schemeList e.value = some l := by
  induction exts with
  | nil => simp [firstSchemes]
  | cons item rest ih =>
    by_cases hk : item.kind = SIGNATURE_ALGORITHMS_EXTENSION
    · simp only [firstSchemes, hk, ↓reduceIte]
      constructor
      · intro h; exact ⟨[], item, rest, by simp, by simp, hk, h⟩
      · rintro ⟨pre, e, post, heq, hpre, _, hl⟩
        cases pre with
        | nil => simp at heq; rw [← heq.1] at hl; exact hl
        | cons x pre' =>
          simp at heq; exact absurd (heq.1 ▸ hk) (hpre x (by simp))
    · simp only [firstSchemes, hk, ↓reduceIte, ih]
      constructor
      · rintro ⟨pre, e, post, heq, hpre, he, hl⟩
        refine ⟨item :: pre, e, post, by simp [heq], ?_, he, hl⟩
        intro x hx; simp at hx; rcases hx with rfl | hx
        · exact hk
        · exact hpre x hx
      · rintro ⟨pre, e, post, heq, hpre, he, hl⟩
        cases pre with
        | nil => simp at heq; rw [← heq.1] at he; exact absurd he hk
        | cons x pre' =>
          simp at heq
          exact ⟨pre', e, post, heq.2, fun y hy => hpre y (by simp [hy]), he, hl⟩

theorem requestedSchemes_some_iff (parse : Bytes → Option (List TlsExtension)) (body : Bytes) (l : List Nat) :
    requestedSchemes parse body = some l ↔
      ∃ context rest exts pre e post, body = context :: rest ∧ parse rest = some exts ∧
        exts = pre ++ e :: post ∧ (∀ x ∈ pre, x.kind ≠ SIGNATURE_ALGORITHMS_EXTENSION) ∧
        e.kind = SIGNATURE_ALGORITHMS_EXTENSION ∧ schemeList e.value = some l := by
  cases body with
  | nil => simp [requestedSchemes, REQUEST_CONTEXT_PREFIX]
  | cons context rest =>
    simp only [requestedSchemes, REQUEST_CONTEXT_PREFIX, List.length_cons, List.drop_succ_cons, List.drop_zero]
    simp only [show (rest.length + 1 < 1) = False by simp, ↓reduceIte]
    cases hp : parse rest with
    | none =>
      constructor
      · intro h; cases h
      · rintro ⟨c, r, x, pre, e, post, hb, hx, _⟩
        simp at hb; obtain ⟨rfl, rfl⟩ := hb
        rw [hp] at hx; cases hx
    | some exts =>
      simp only [firstSchemes_some_iff]
      constructor
      · rintro ⟨pre, e, post, h⟩; exact ⟨context, rest, exts, pre, e, post, rfl, hp, h⟩
      · rintro ⟨c, r, x, pre, e, post, hb, hx, h⟩
        simp at hb; obtain ⟨rfl, rfl⟩ := hb
        rw [hp] at hx; simp at hx; subst hx
        exact ⟨pre, e, post, h⟩

/-! ### `client_scheme` -/

theorem clientScheme_some_iff (kind : PrivateKeyKind) (schemes : List Nat) (w : Nat) :
    clientScheme kind schemes = some w ↔ w = schemeFor kind ∧ schemeFor kind ∈ schemes := by
  unfold clientScheme
  by_cases h : schemeFor kind ∈ schemes
  · simp [h, eq_comm]
  · simp [h]

theorem clientScheme_none_iff (kind : PrivateKeyKind) (schemes : List Nat) :
    clientScheme kind schemes = none ↔ schemeFor kind ∉ schemes := by
  unfold clientScheme
  by_cases h : schemeFor kind ∈ schemes <;> simp [h]

/-! ### The content of a client CertificateVerify -/

theorem clientVerifyContent_eq (hash : Bytes) :
    clientVerifyContent hash =
      List.replicate 64 0x20 ++ asciiOctets "TLS 1.3, client CertificateVerify" ++ [0] ++ hash := rfl

theorem clientVerifyContent_ne_server (hash hash' : Bytes) : clientVerifyContent hash ≠ serverVerifyContent hash' := by
  intro heq
  simp only [clientVerifyContent, serverVerifyContent] at heq
  have := (List.append_inj heq (by decide)).1
  exact absurd this (by decide)

/-! ### The client's Certificate, read by the server -/

theorem clientCertificateChain_none_iff (decode : Bytes → Except ChainFailure (List Bytes)) (body : Bytes) :
    clientCertificateChain decode body = .noClientCertificate ↔ body = EMPTY_CERTIFICATE_BODY := by
  unfold clientCertificateChain
  by_cases h : body = EMPTY_CERTIFICATE_BODY
  · simp [h]
  · simp only [h, ↓reduceIte]; cases decode body <;> simp

theorem clientCertificateChain_chain_iff (decode : Bytes → Except ChainFailure (List Bytes)) (body : Bytes)
    (chain : List Bytes) :
    clientCertificateChain decode body = .clientChainOf chain ↔
      body ≠ EMPTY_CERTIFICATE_BODY ∧ decode body = .ok chain := by
  unfold clientCertificateChain
  by_cases h : body = EMPTY_CERTIFICATE_BODY
  · simp [h]
  · simp only [h, ↓reduceIte]; cases decode body <;> simp [h]

theorem clientCertificateChain_failed_iff (decode : Bytes → Except ChainFailure (List Bytes)) (body : Bytes)
    (failure : ChainFailure) :
    clientCertificateChain decode body = .clientChainFailed failure ↔
      body ≠ EMPTY_CERTIFICATE_BODY ∧ decode body = .error failure := by
  unfold clientCertificateChain
  by_cases h : body = EMPTY_CERTIFICATE_BODY
  · simp [h]
  · simp only [h, ↓reduceIte]; cases decode body <;> simp [h]

theorem emptyClientCertificate_eq :
    emptyClientCertificate = some ([CERTIFICATE, 0, 0, 4] ++ EMPTY_CERTIFICATE_BODY) := by decide

/-- The body of a client's empty Certificate is read as no certificate, whatever the chain decoder. -/
theorem emptyClientCertificate_read (decode : Bytes → Except ChainFailure (List Bytes)) :
    ∃ message, emptyClientCertificate = some message ∧
      clientCertificateChain decode (message.drop 4) = .noClientCertificate :=
  ⟨_, emptyClientCertificate_eq, by simp [clientCertificateChain, EMPTY_CERTIFICATE_BODY]⟩

end NetCrypto.TlsClientAuthProof
