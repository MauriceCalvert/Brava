import NetCrypto.TlsServerHelloImpl
/-!
The negotiation of the TLS 1.3 server (model `TlsServerHelloImpl`) against
R-17-NET-17, each decision characterised exactly (`↔`):

* `chooseSuite_some_iff`, `chooseSuite_none_iff`: the suite is the first in
  the client's order that the server supports, and none only when the
  client lists neither supported suite;
* `chooseShare_*_iff`: an X25519 share before a P-256 share (the first
  share of the group), otherwise a HelloRetryRequest for x25519 before
  secp256r1 among the client's supported groups, otherwise no group;
* `retriedShare_some_iff`: the second ClientHello is accepted exactly when
  it is the first with its key shares replaced by one share of the
  requested group, and that share is the one used;
* `chooseProtocol_*_iff`: no ALPN without the client's offer or a server
  list, otherwise the first server protocol the client offers, otherwise
  `no_application_protocol`;
* `chooseIdentity_some_iff`, `chooseIdentity_none_iff`: the first identity,
  in settings order, that is a candidate (it names the client's host, or no
  identity does) and whose signature scheme the client lists; none
  (`handshake_failure`) only when no identity fits.
-/
namespace NetCrypto.TlsServerHelloProof
open NetCrypto.TlsServerHelloImpl

/-- A suite word the server supports. -/
def Supported (w : Nat) : Prop := w = AES128_GCM_SUITE ∨ w = CHACHA20_POLY1305_SUITE

def suiteWord : RecordCipher → Nat
  | .aes128Gcm => AES128_GCM_SUITE
  | .chacha20Poly1305 => CHACHA20_POLY1305_SUITE

/-! ### Suite -/

theorem chooseSuite_some_iff (suites : List Nat) (c : RecordCipher) :
    chooseSuite suites = some c ↔
      ∃ pre rest, suites = pre ++ suiteWord c :: rest ∧ ∀ w ∈ pre, ¬ Supported w := by
  induction suites with
  | nil =>
    simp [chooseSuite]
  | cons w rest ih =>
    by_cases ha : w = AES128_GCM_SUITE
    · have hv : chooseSuite (w :: rest) = some .aes128Gcm := by simp [chooseSuite, ha]
      rw [hv]
      constructor
      · intro h
        cases h
        exact ⟨[], rest, by simp [ha, suiteWord], by simp⟩
      · rintro ⟨pre, r, he, hp⟩
        cases pre with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at he
          cases c with
          | aes128Gcm => rfl
          | chacha20Poly1305 => simp [suiteWord, ha, AES128_GCM_SUITE, CHACHA20_POLY1305_SUITE] at he
        | cons x xs =>
          simp only [List.cons_append, List.cons.injEq] at he
          exact absurd (Or.inl (he.1 ▸ ha)) (hp x (by simp))
    · by_cases hc : w = CHACHA20_POLY1305_SUITE
      · have hv : chooseSuite (w :: rest) = some .chacha20Poly1305 := by
          simp [chooseSuite, hc, AES128_GCM_SUITE, CHACHA20_POLY1305_SUITE]
        rw [hv]
        constructor
        · intro h
          cases h
          exact ⟨[], rest, by simp [hc, suiteWord], by simp⟩
        · rintro ⟨pre, r, he, hp⟩
          cases pre with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at he
            cases c with
            | chacha20Poly1305 => rfl
            | aes128Gcm => exact absurd he.1 (by simpa [suiteWord] using ha)
          | cons x xs =>
            simp only [List.cons_append, List.cons.injEq] at he
            exact absurd (Or.inr (he.1 ▸ hc)) (hp x (by simp))
      · have hv : chooseSuite (w :: rest) = chooseSuite rest := by simp [chooseSuite, ha, hc]
        rw [hv, ih]
        constructor
        · rintro ⟨pre, r, he, hp⟩
          refine ⟨w :: pre, r, by simp [he], ?_⟩
          intro x hx
          rcases List.mem_cons.mp hx with h | h
          · subst h; rintro (h | h) <;> contradiction
          · exact hp x h
        · rintro ⟨pre, r, he, hp⟩
          cases pre with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at he
            cases c with
            | aes128Gcm => exact absurd he.1 (by simpa [suiteWord] using ha)
            | chacha20Poly1305 => exact absurd he.1 (by simpa [suiteWord] using hc)
          | cons x xs =>
            simp only [List.cons_append, List.cons.injEq] at he
            exact ⟨xs, r, he.2, fun y hy => hp y (by simp [hy])⟩

theorem chooseSuite_none_iff (suites : List Nat) :
    chooseSuite suites = none ↔ ∀ w ∈ suites, ¬ Supported w := by
  induction suites with
  | nil => simp [chooseSuite]
  | cons w rest ih =>
    by_cases ha : w = AES128_GCM_SUITE
    · simp [chooseSuite, ha, Supported]
    · by_cases hc : w = CHACHA20_POLY1305_SUITE
      · simp [chooseSuite, hc, Supported, AES128_GCM_SUITE, CHACHA20_POLY1305_SUITE]
      · simp only [chooseSuite, if_neg ha, if_neg hc, ih, List.mem_cons, forall_eq_or_imp]
        constructor
        · intro h; exact ⟨by rintro (h | h) <;> contradiction, h⟩
        · exact fun h => h.2

/-! ### Key share -/

/-- `k` is the key of the first share of group `code`. -/
def FirstShare (shares : List OfferedShare) (code : Nat) (k : Bytes) : Prop :=
  ∃ pre rest, shares = pre ++ ⟨code, k⟩ :: rest ∧ ∀ s ∈ pre, s.code ≠ code

def NoShare (shares : List OfferedShare) (code : Nat) : Prop := ∀ s ∈ shares, s.code ≠ code

theorem shareFor_some_iff (shares : List OfferedShare) (code : Nat) (k : Bytes) :
    shareFor shares code = some k ↔ FirstShare shares code k := by
  induction shares with
  | nil => simp [shareFor, FirstShare]
  | cons s rest ih =>
    by_cases h : s.code = code
    · simp only [shareFor, if_pos h, Option.some.injEq]
      constructor
      · intro hk; subst hk
        exact ⟨[], rest, by cases s; simp_all, by simp⟩
      · rintro ⟨pre, r, he, hp⟩
        cases pre with
        | nil => simp only [List.nil_append, List.cons.injEq] at he; rw [he.1]
        | cons x xs =>
          simp only [List.cons_append, List.cons.injEq] at he
          exact absurd (he.1 ▸ h) (hp x (by simp))
    · simp only [shareFor, if_neg h, ih, FirstShare]
      constructor
      · rintro ⟨pre, r, he, hp⟩
        refine ⟨s :: pre, r, by simp [he], ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with hx | hx
        · subst hx; exact h
        · exact hp x hx
      · rintro ⟨pre, r, he, hp⟩
        cases pre with
        | nil => simp only [List.nil_append, List.cons.injEq] at he; exact absurd (he.1 ▸ rfl) h
        | cons x xs =>
          simp only [List.cons_append, List.cons.injEq] at he
          exact ⟨xs, r, he.2, fun y hy => hp y (by simp [hy])⟩

theorem shareFor_none_iff (shares : List OfferedShare) (code : Nat) :
    shareFor shares code = none ↔ NoShare shares code := by
  induction shares with
  | nil => simp [shareFor, NoShare]
  | cons s rest ih =>
    by_cases h : s.code = code
    · simp [shareFor, h, NoShare]
    · simp only [shareFor, if_neg h, ih, NoShare, List.mem_cons, forall_eq_or_imp]
      exact ⟨fun hr => ⟨h, hr⟩, fun hr => hr.2⟩

theorem chooseShare_x25519_iff (o : ClientHelloOffer) (k : Bytes) :
    chooseShare o = .useShare ⟨.x25519, k⟩ ↔ FirstShare o.shares X25519_CODE k := by
  rw [← shareFor_some_iff]
  unfold chooseShare
  cases hx : shareFor o.shares X25519_CODE with
  | some kx => simp
  | none =>
    simp only [reduceCtorEq, iff_false]
    cases shareFor o.shares P256_CODE <;> simp <;> by_cases h1 : X25519_CODE ∈ o.groups <;> by_cases h2 : P256_CODE ∈ o.groups <;> simp [h1, h2]

theorem chooseShare_p256_iff (o : ClientHelloOffer) (k : Bytes) :
    chooseShare o = .useShare ⟨.p256, k⟩ ↔
      NoShare o.shares X25519_CODE ∧ FirstShare o.shares P256_CODE k := by
  rw [← shareFor_some_iff, ← shareFor_none_iff]
  unfold chooseShare
  cases hx : shareFor o.shares X25519_CODE with
  | some kx => simp
  | none =>
    cases hp : shareFor o.shares P256_CODE with
    | some kp => simp
    | none => simp only [true_and, reduceCtorEq, iff_false]; by_cases h1 : X25519_CODE ∈ o.groups <;> by_cases h2 : P256_CODE ∈ o.groups <;> simp [h1, h2]

theorem chooseShare_retry_x25519_iff (o : ClientHelloOffer) :
    chooseShare o = .retryGroup .x25519 ↔
      NoShare o.shares X25519_CODE ∧ NoShare o.shares P256_CODE ∧ X25519_CODE ∈ o.groups := by
  rw [← shareFor_none_iff, ← shareFor_none_iff]
  unfold chooseShare
  cases hx : shareFor o.shares X25519_CODE with
  | some kx => simp
  | none =>
    cases hp : shareFor o.shares P256_CODE with
    | some kp => simp
    | none => simp only [true_and]; by_cases h1 : X25519_CODE ∈ o.groups <;> by_cases h2 : P256_CODE ∈ o.groups <;> simp [h1, h2]

theorem chooseShare_retry_p256_iff (o : ClientHelloOffer) :
    chooseShare o = .retryGroup .p256 ↔
      NoShare o.shares X25519_CODE ∧ NoShare o.shares P256_CODE ∧ X25519_CODE ∉ o.groups ∧
        P256_CODE ∈ o.groups := by
  rw [← shareFor_none_iff, ← shareFor_none_iff]
  unfold chooseShare
  cases hx : shareFor o.shares X25519_CODE with
  | some kx => simp
  | none =>
    cases hp : shareFor o.shares P256_CODE with
    | some kp => simp
    | none => simp only [true_and]; by_cases h1 : X25519_CODE ∈ o.groups <;> by_cases h2 : P256_CODE ∈ o.groups <;> simp [h1, h2]

theorem chooseShare_none_iff (o : ClientHelloOffer) :
    chooseShare o = .noCommonGroup ↔
      NoShare o.shares X25519_CODE ∧ NoShare o.shares P256_CODE ∧ X25519_CODE ∉ o.groups ∧
        P256_CODE ∉ o.groups := by
  rw [← shareFor_none_iff, ← shareFor_none_iff]
  unfold chooseShare
  cases hx : shareFor o.shares X25519_CODE with
  | some kx => simp
  | none =>
    cases hp : shareFor o.shares P256_CODE with
    | some kp => simp
    | none => simp only [true_and]; by_cases h1 : X25519_CODE ∈ o.groups <;> by_cases h2 : P256_CODE ∈ o.groups <;> simp [h1, h2]

/-! ### The second ClientHello -/

theorem sameName_iff (a b : Option String) : sameName a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [sameName]

theorem sameProtocols_iff (a b : Option (List Bytes)) : sameProtocols a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [sameProtocols]

theorem sameName_self (a : Option String) : sameName a a = true := (sameName_iff a a).mpr rfl

theorem sameProtocols_self (a : Option (List Bytes)) : sameProtocols a a = true := (sameProtocols_iff a a).mpr rfl

theorem retriedShare_some_iff (first second : ClientHelloOffer) (requested : KeyGroup) (share : KeyShare) :
    retriedShare first second requested = some share ↔
      share.named = requested ∧
        second = { first with shares := [⟨groupWord requested, share.publicKey⟩] } := by
  constructor
  · intro h
    unfold retriedShare at h
    split at h
    · cases h
    · rename_i hcond
      simp only [not_or, ne_eq, Classical.not_not, Bool.not_eq_false, sameName_iff, sameProtocols_iff] at hcond
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, _⟩ := hcond
      split at h
      · rename_i one hs
        split at h
        · cases h
        · rename_i hc
          simp only [ne_eq, Classical.not_not] at hc
          cases h
          refine ⟨rfl, ?_⟩
          obtain ⟨r1, s1, su1, g1, sh1, sc1, n1, p1⟩ := first
          obtain ⟨r2, s2, su2, g2, sh2, sc2, n2, p2⟩ := second
          simp only at h1 h2 h3 h4 h5 h6 h7 hs ⊢
          simp only [ClientHelloOffer.mk.injEq]
          refine ⟨h1, h2, h3, h4, ?_, h5, h6.symm, h7.symm⟩
          rw [hs]
          obtain ⟨c, k⟩ := one
          simp only at hc
          simp [hc]
      · cases h
  · rintro ⟨hn, rfl⟩
    obtain ⟨named, key⟩ := share
    simp only at hn
    subst hn
    simp [retriedShare, sameName_self, sameProtocols_self]

/-! ### ALPN -/

theorem protocolLoop_agreed_iff (client : List Bytes) (server : List Bytes) (base i : Nat) :
    protocolLoop client base server = .protocolAgreed i ↔
      ∃ pre p rest, server = pre ++ p :: rest ∧ i = base + pre.length + 1 ∧ p ∈ client ∧ ∀ q ∈ pre, q ∉ client := by
  induction server generalizing base with
  | nil => simp [protocolLoop]
  | cons p rest ih =>
    by_cases hp : p ∈ client
    · simp only [protocolLoop, if_pos hp, ProtocolChoice.protocolAgreed.injEq]
      constructor
      · intro h; exact ⟨[], p, rest, rfl, by simp [h], hp, by simp⟩
      · rintro ⟨pre, q, r, he, hi, hq, hn⟩
        cases pre with
        | nil => simp at hi; omega
        | cons x xs =>
          simp only [List.cons_append, List.cons.injEq] at he
          exact absurd (he.1 ▸ hp) (hn x (by simp))
    · simp only [protocolLoop, if_neg hp, ih]
      constructor
      · rintro ⟨pre, q, r, he, hi, hq, hn⟩
        refine ⟨p :: pre, q, r, by simp [he], by simp [hi]; omega, hq, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with hx | hx
        · subst hx; exact hp
        · exact hn x hx
      · rintro ⟨pre, q, r, he, hi, hq, hn⟩
        cases pre with
        | nil => simp only [List.nil_append, List.cons.injEq] at he; exact absurd (he.1 ▸ hq) hp
        | cons x xs =>
          simp only [List.cons_append, List.cons.injEq] at he
          refine ⟨xs, q, r, he.2, by simp at hi; omega, hq, fun y hy => hn y (by simp [hy])⟩

theorem protocolLoop_none_iff (client server : List Bytes) (base : Nat) :
    protocolLoop client base server = .noCommonProtocol ↔ ∀ q ∈ server, q ∉ client := by
  induction server generalizing base with
  | nil => simp [protocolLoop]
  | cons p rest ih =>
    by_cases hp : p ∈ client
    · simp [protocolLoop, hp]
    · simp only [protocolLoop, if_neg hp, ih, List.mem_cons, forall_eq_or_imp]
      exact ⟨fun h => ⟨hp, h⟩, fun h => h.2⟩

theorem protocolLoop_ne_offered (client server : List Bytes) (base : Nat) :
    protocolLoop client base server ≠ .noProtocolOffered := by
  induction server generalizing base with
  | nil => simp [protocolLoop]
  | cons p rest ih => simp only [protocolLoop]; by_cases hp : p ∈ client <;> simp [hp, ih]

theorem chooseProtocol_offered_iff (server : List Bytes) (offered : Option (List Bytes)) :
    chooseProtocol server offered = .noProtocolOffered ↔ offered = none ∨ server = [] := by
  cases offered with
  | none => simp [chooseProtocol]
  | some client =>
    simp only [chooseProtocol, List.length_eq_zero_iff, reduceCtorEq, false_or]
    by_cases h : server = []
    · simp [h]
    · simp [h, protocolLoop_ne_offered]

theorem chooseProtocol_agreed_iff (server : List Bytes) (offered : Option (List Bytes)) (i : Nat) :
    chooseProtocol server offered = .protocolAgreed i ↔
      ∃ client pre p rest, offered = some client ∧ server = pre ++ p :: rest ∧ i = pre.length + 1 ∧
        p ∈ client ∧ ∀ q ∈ pre, q ∉ client := by
  cases offered with
  | none => simp [chooseProtocol]
  | some client =>
    simp only [chooseProtocol, List.length_eq_zero_iff, Option.some.injEq]
    by_cases h : server = []
    · subst h; simp
    · rw [if_neg h, protocolLoop_agreed_iff]
      constructor
      · rintro ⟨pre, p, r, he, hi, hp, hn⟩; exact ⟨client, pre, p, r, rfl, he, by omega, hp, hn⟩
      · rintro ⟨c, pre, p, r, hc, he, hi, hp, hn⟩; subst hc; exact ⟨pre, p, r, he, by omega, hp, hn⟩

theorem chooseProtocol_none_iff (server : List Bytes) (offered : Option (List Bytes)) :
    chooseProtocol server offered = .noCommonProtocol ↔
      ∃ client, offered = some client ∧ server ≠ [] ∧ ∀ q ∈ server, q ∉ client := by
  cases offered with
  | none => simp [chooseProtocol]
  | some client =>
    simp only [chooseProtocol, List.length_eq_zero_iff, Option.some.injEq]
    by_cases h : server = []
    · simp [h]
    · rw [if_neg h, protocolLoop_none_iff]
      exact ⟨fun hq => ⟨client, rfl, h, hq⟩, fun ⟨c, hc, _, hq⟩ => hc ▸ hq⟩

/-! ### Identity -/

/-- Identity `index` (1-based) of kind `kind` fits: it is a candidate (its
leaf names the client's host, or no identity's does) and the client lists
its signature scheme. -/
def Fits (named : List Bool) (schemes : List Nat) (index : Nat) (kind : PrivateKeyKind) : Prop :=
  (true ∈ named → getAt named index = some true) ∧ schemeFor kind ∈ schemes

theorem identityLoop_fit {named : List Bool} {schemes : List Nat} {base : Nat} {kind : PrivateKeyKind}
    (rest : List PrivateKeyKind) (h : Fits named schemes (base + 1) kind) :
    identityLoop named (decide (true ∈ named)) schemes base (kind :: rest) = some (base + 1) := by
  obtain ⟨h1, h2⟩ := h
  by_cases hn : true ∈ named
  · have hg := h1 hn
    simp [identityLoop, hn, hg, h2]
  · simp [identityLoop, hn, h2]

theorem identityLoop_skip {named : List Bool} {schemes : List Nat} {base : Nat} {kind : PrivateKeyKind}
    (rest : List PrivateKeyKind) (h : ¬ Fits named schemes (base + 1) kind) :
    identityLoop named (decide (true ∈ named)) schemes base (kind :: rest) =
      identityLoop named (decide (true ∈ named)) schemes (base + 1) rest := by
  by_cases hn : true ∈ named
  · cases hg : getAt named (base + 1) with
    | none => simp [identityLoop, hn, hg]
    | some flag =>
      cases flag with
      | false => simp [identityLoop, hn, hg]
      | true =>
        have hs : schemeFor kind ∉ schemes := fun hs => h ⟨fun _ => hg, hs⟩
        simp [identityLoop, hn, hg, hs]
  · have hs : schemeFor kind ∉ schemes := fun hs => h ⟨fun hh => absurd hh hn, hs⟩
    simp [identityLoop, hn, hs]

theorem identityLoop_some_iff (named : List Bool) (schemes : List Nat) (kinds : List PrivateKeyKind) (base i : Nat) :
    identityLoop named (decide (true ∈ named)) schemes base kinds = some i ↔
      ∃ pre kind rest, kinds = pre ++ kind :: rest ∧ i = base + pre.length + 1 ∧
        Fits named schemes i kind ∧
        ∀ j (hj : j < pre.length), ¬ Fits named schemes (base + j + 1) pre[j] := by
  induction kinds generalizing base with
  | nil => simp [identityLoop]
  | cons kind rest ih =>
    by_cases hf : Fits named schemes (base + 1) kind
    · rw [identityLoop_fit rest hf, Option.some.injEq]
      constructor
      · intro h; subst h; exact ⟨[], kind, rest, rfl, by simp, hf, by simp⟩
      · rintro ⟨pre, k, r, he, hi, _, hn⟩
        cases pre with
        | nil => simp at hi; omega
        | cons x xs =>
          simp only [List.cons_append, List.cons.injEq] at he
          have h0 := hn 0 (by simp)
          simp only [List.getElem_cons_zero, Nat.add_zero] at h0
          exact absurd (he.1 ▸ hf) h0
    · rw [identityLoop_skip rest hf, ih]
      constructor
      · rintro ⟨pre, k, r, he, hi, hk, hn⟩
        refine ⟨kind :: pre, k, r, by simp [he], by simp [hi]; omega, hk, ?_⟩
        intro j hj
        cases j with
        | zero => simpa using hf
        | succ j =>
          have := hn j (by simpa using hj)
          simpa [show base + (j + 1) + 1 = base + 1 + j + 1 by omega] using this
      · rintro ⟨pre, k, r, he, hi, hk, hn⟩
        cases pre with
        | nil => simp only [List.nil_append, List.cons.injEq] at he; simp at hi; subst hi; exact absurd (he.1 ▸ hk) hf
        | cons x xs =>
          simp only [List.cons_append, List.cons.injEq] at he
          refine ⟨xs, k, r, he.2, by simp at hi; omega, hk, ?_⟩
          intro j hj
          have := hn (j + 1) (by simp; omega)
          simpa [show base + 1 + j + 1 = base + (j + 1) + 1 by omega] using this

theorem chooseIdentity_some_iff (kinds : List PrivateKeyKind) (named : List Bool) (schemes : List Nat) (i : Nat) :
    chooseIdentity kinds named schemes = some i ↔
      ∃ pre kind rest, kinds = pre ++ kind :: rest ∧ i = pre.length + 1 ∧ Fits named schemes i kind ∧
        ∀ j (hj : j < pre.length), ¬ Fits named schemes (j + 1) pre[j] := by
  unfold chooseIdentity
  rw [identityLoop_some_iff]
  simp only [Nat.zero_add]

theorem identityLoop_none_iff (named : List Bool) (schemes : List Nat) (kinds : List PrivateKeyKind) (base : Nat) :
    identityLoop named (decide (true ∈ named)) schemes base kinds = none ↔
      ∀ j (hj : j < kinds.length), ¬ Fits named schemes (base + j + 1) kinds[j] := by
  induction kinds generalizing base with
  | nil => simp [identityLoop]
  | cons kind rest ih =>
    by_cases hf : Fits named schemes (base + 1) kind
    · rw [identityLoop_fit rest hf]
      simp only [reduceCtorEq, false_iff]
      intro h
      exact h 0 (by simp) (by simpa only [List.getElem_cons_zero, Nat.add_zero] using hf)
    · rw [identityLoop_skip rest hf, ih]
      constructor
      · intro h j hj
        cases j with
        | zero => simpa using hf
        | succ j =>
          have := h j (by simpa using hj)
          simpa [show base + (j + 1) + 1 = base + 1 + j + 1 by omega] using this
      · intro h j hj
        have := h (j + 1) (by simp; omega)
        simpa [show base + 1 + j + 1 = base + (j + 1) + 1 by omega] using this

theorem chooseIdentity_none_iff (kinds : List PrivateKeyKind) (named : List Bool) (schemes : List Nat) :
    chooseIdentity kinds named schemes = none ↔
      ∀ j (hj : j < kinds.length), ¬ Fits named schemes (j + 1) kinds[j] := by
  unfold chooseIdentity
  rw [identityLoop_none_iff]
  simp only [Nat.zero_add]

end NetCrypto.TlsServerHelloProof
