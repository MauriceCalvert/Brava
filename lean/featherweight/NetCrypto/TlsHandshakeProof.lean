import NetCrypto.TlsHandshakeImpl
namespace NetCrypto.TlsHandshake

/-! ### The monitor over traces -/

theorem mrun_append (q : Q) (a b : List Act) : mrun q (a ++ b) = (mrun q a).bind (fun q' => mrun q' b) := by
  simp [mrun, List.foldlM_append]

def Reach (s : St) (q : Q) : Prop := mrun .start s.trace = some q

def Live (q : Q) : Prop := q ≠ .mustAbort ∧ q ≠ .aborted

/-- The run so far conforms and owes no alert. -/
def Fine (s : St) : Prop := ∃ q, Reach s q ∧ q ≠ .mustAbort

theorem reach_emit {s : St} {q q' : Q} {a : Act} (h : Reach s q) (step : mstep q a = some q') :
    Reach (emit a s) q' := by
  unfold Reach emit at *
  simp only [mrun_append, h, Option.bind_some]
  simp [mrun, step]

theorem reach_emits {s : St} {q q' : Q} {acts : List Act} (h : Reach s q) (run : mrun q acts = some q') :
    Reach { s with trace := s.trace ++ acts } q' := by
  unfold Reach at *
  simp only [mrun_append, h, Option.bind_some, run]

theorem neutral_alert {q : Q} (hl : Live q) (d : Nat) : mstep q (.alert d) = some q := by
  obtain ⟨h1, h2⟩ := hl
  cases q <;> simp_all [mstep]

theorem neutral_abandon {q : Q} (hl : Live q) : mstep q .abandon = some q := by
  obtain ⟨h1, h2⟩ := hl
  cases q <;> simp_all [mstep]

theorem neutral_sendPlain {q : Q} (hl : Live q) (b : Bytes) : mstep q (.sendPlain b) = some q := by
  obtain ⟨h1, h2⟩ := hl
  cases q <;> simp_all [mstep]

theorem neutral_sendRecord {q : Q} (hl : Live q) (p : Nat) (c : RecordContent) (b : Bytes) :
    mstep q (.sendRecord p c b) = some q := by
  obtain ⟨h1, h2⟩ := hl
  cases q <;> simp_all [mstep]

theorem fine_alert {s : St} {q : Q} (h : Reach s q) (hl : Live q) (d : Nat) : Fine (alert d s) :=
  ⟨q, reach_emit h (neutral_alert hl d), hl.1⟩

theorem fine_abandon {s : St} {q : Q} (h : Reach s q) (hl : Live q) : Fine (emit .abandon s) :=
  ⟨q, reach_emit h (neutral_abandon hl), hl.1⟩

theorem fine_of {s : St} {q : Q} (h : Reach s q) (hl : Live q) : Fine s := ⟨q, h, hl.1⟩

theorem fine_helloAlert {s : St} {q : Q} (h : Reach s q) (hl : Live q) (f : HelloFailure) :
    Fine (sendHelloAlert f s) := by
  cases f <;> exact fine_alert h hl _

theorem live_advance {q : Q} (hl : Live q) (k : Nat) : Live (advance q k) := by
  obtain ⟨h1, h2⟩ := hl
  cases q <;> simp_all [advance, Live] <;> split <;> simp

theorem mstep_read {q : Q} (hl : Live q) (m : Msg) :
    mstep q (.read m) = if m.kind ∈ allowed q then some (advance q m.kind) else some .mustAbort := by
  obtain ⟨h1, h2⟩ := hl
  cases q <;> simp_all [mstep]

/-! ### `next_message` -/

theorem receive_trace (s : St) : (receive s).2.trace = s.trace := by
  unfold receive; split <;> rfl

theorem reach_receive {s s2 : St} {r : RecordRead} {q : Q} (h : Reach s q) (hr : receive s = (r, s2)) :
    Reach s2 q := by
  have := receive_trace s
  rw [hr] at this
  unfold Reach at *
  rw [this]; exact h

theorem nextLoop_some {W : World} {sending e alt} : ∀ fuel reader frag prot part s fm s',
    nextLoop W sending e alt fuel reader frag prot part s = (some fm, s') →
    s'.trace = s.trace ++ [.read fm.message] ∧ (fm.message.kind = e ∨ alt = some fm.message.kind) ∧
    ((e = SERVER_HELLO ∨ e = FINISHED) → fm.cursor.buffered = []) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ s fm s' h; simp [nextLoop] at h
  | succ n ih =>
    intro reader frag prot part s fm s' h
    simp only [nextLoop] at h
    split at h
    · simp at h
    · rename_i m rem _
      split at h
      · simp at h
      · rename_i hok
        simp only [Prod.mk.injEq, Option.some.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨rfl, Classical.byContradiction fun hc => hok (Or.inl hc), fun hb => ?_⟩
        exact List.eq_nil_of_length_eq_zero (Classical.byContradiction fun hc => hok (Or.inr ⟨hb, hc⟩))
    · rename_i next _
      split at h
      · simp at h
      · simp at h
      · rename_i incoming np s2 hr
        have ht : s2.trace = s.trace := by
          have := receive_trace s; rw [hr] at this; exact this
        split at h
        · split at h
          · simp at h
          · have := ih _ _ _ _ _ _ _ h; rw [ht] at this; exact this
        · have := ih _ _ _ _ _ _ _ h; rw [ht] at this; exact this
        · split at h <;> simp at h
        · simp at h

theorem nextMessage_some {W : World} {cur sending e alt s fm s'}
    (h : nextMessage W cur sending e alt s = (some fm, s')) :
    s'.trace = s.trace ++ [.read fm.message] ∧ (fm.message.kind = e ∨ alt = some fm.message.kind) ∧
    ((e = SERVER_HELLO ∨ e = FINISHED) → fm.cursor.buffered = []) :=
  nextLoop_some _ _ _ _ _ _ _ _ h

/-- The types `next_message` is asked for are those the state allows. -/
def Expects (q : Q) (e : Nat) (alt : Option Nat) : Prop := ∀ k, k ∈ allowed q ↔ (k = e ∨ alt = some k)

theorem nextLoop_none {W : World} {sending e alt} {q : Q} (hl : Live q) :
    ∀ fuel reader frag prot part s s', Reach s q →
    nextLoop W sending e alt fuel reader frag prot part s = (none, s') → Fine s' := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ _ _ s s' hr h
    simp only [nextLoop, Prod.mk.injEq] at h
    rw [← h.2]; exact fine_alert hr hl _
  | succ n ih =>
    intro reader frag prot part s s' hr h
    simp only [nextLoop] at h
    split at h
    · simp only [Prod.mk.injEq] at h; rw [← h.2]; exact fine_alert hr hl _
    · rename_i m rem _
      split at h
      · simp only [Prod.mk.injEq] at h
        rw [← h.2]
        by_cases hk : m.kind ∈ allowed q
        · have hread := reach_emit (a := .read m) (q' := advance q m.kind) hr (by simp [mstep_read hl m, hk])
          exact fine_alert hread (live_advance hl _) _
        · have hread := reach_emit (a := .read m) (q' := .mustAbort) hr (by simp [mstep_read hl m, hk])
          exact ⟨.aborted, reach_emit hread (by simp [mstep, UNEXPECTED_MESSAGE, alertDescription]), by simp⟩
      · simp at h
    · rename_i next _
      split at h
      · rename_i reason s2 hrc
        simp only [Prod.mk.injEq] at h; rw [← h.2]
        exact fine_alert (reach_receive hr hrc) hl _
      · rename_i s2 hrc
        simp only [Prod.mk.injEq] at h; rw [← h.2]
        exact fine_of (reach_receive hr hrc) hl
      · rename_i incoming np s2 hrc
        have hr2 := reach_receive hr hrc
        split at h
        · split at h
          · simp only [Prod.mk.injEq] at h; rw [← h.2]; exact fine_alert hr2 hl _
          · exact ih _ _ _ _ _ _ hr2 h
        · exact ih _ _ _ _ _ _ hr2 h
        · split at h
          · simp only [Prod.mk.injEq] at h; rw [← h.2]; exact fine_abandon hr2 hl
          · simp only [Prod.mk.injEq] at h; rw [← h.2]; exact fine_of hr2 hl
        · simp only [Prod.mk.injEq] at h; rw [← h.2]; exact fine_alert hr2 hl _

theorem nextMessage_none {W : World} {cur sending e alt s s'} {q : Q} (hl : Live q)
    (hr : Reach s q) (h : nextMessage W cur sending e alt s = (none, s')) : Fine s' :=
  nextLoop_none hl _ _ _ _ _ _ _ hr h

/-- After a message `next_message` returns, the monitor has taken it. -/
theorem nextMessage_reach {W : World} {cur sending e alt s fm s'} {q : Q} (hl : Live q) (hx : Expects q e alt)
    (hr : Reach s q) (h : nextMessage W cur sending e alt s = (some fm, s')) :
    Reach s' (advance q fm.message.kind) ∧ fm.message.kind ∈ allowed q := by
  obtain ⟨ht, hk, _⟩ := nextMessage_some h
  have hin : fm.message.kind ∈ allowed q := (hx _).2 hk
  have := reach_emit (a := .read fm.message) (q' := advance q fm.message.kind) hr (by simp [mstep_read hl fm.message, hin])
  unfold Reach emit at this
  unfold Reach
  rw [ht]; exact ⟨this, hin⟩

theorem nextMessage_kind {W : World} {cur sending e s fm s'} (h : nextMessage W cur sending e none s = (some fm, s')) :
    fm.message.kind = e := by
  have := (nextMessage_some h).2.1; simpa using this

/-! ### Success paths: what a run that goes on did -/

section Shapes
variable {W : World}

theorem checkServerHello_some {body offer s c s'} (h : checkServerHello W body offer s = (some c, s')) :
    s' = s ∧ W.decodeServerChoice body offer = .ok c := by
  unfold checkServerHello at h
  split at h
  · rename_i heq; simp only [Prod.mk.injEq, Option.some.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, heq⟩
  · simp at h

theorem agreeShare_some {lk peer c t s ah s'} (h : agreeShare W lk peer c t s = (some ah, s')) :
    s' = s ∧ ah.cipher = c ∧ ah.transcript = t := by
  unfold agreeShare agreeTail at h
  repeat' split at h
  all_goals first
    | (simp at h; done)
    | (simp only [Prod.mk.injEq, Option.some.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl, rfl⟩)

theorem retryHello_some {original firstKey cipher requested cookie first retryMessage s ah s'}
    (h : retryHello W original firstKey cipher requested cookie first retryMessage s = (some ah, s')) :
    ∃ ch2 sh mh, sh.kind = SERVER_HELLO ∧ W.handshakeMessage MESSAGE_HASH (W.sha [first]) = some mh ∧
      s'.trace = s.trace ++ [.sendPlain ch2, .read sh, .hello false] ∧
      ah.transcript = [mh, retryMessage, ch2, sh.encoded] := by
  unfold retryHello at h
  simp only at h
  split at h
  · simp at h
  · rename_i localShare _
    split at h
    · rename_i second compressed _ hm
      split at h
      · simp at h
      · split at h
        · simp at h
        · rename_i reply s2 hn
          split at h
          · simp at h
          · simp at h
          · rename_i chosen share s3 hc
            obtain ⟨rfl, -⟩ := checkServerHello_some hc
            split at h
            · simp at h
            · obtain ⟨rfl, -, ht⟩ := agreeShare_some h
              obtain ⟨tr, -, -⟩ := nextMessage_some hn
              refine ⟨second, reply.message, compressed, nextMessage_kind hn, hm, ?_, ht⟩
              simp [emit, tr]
    · simp at h

/-- The ClientHello ... ServerHello phase: the acts and the transcript it leaves. -/
def HelloPhase (W : World) (offer : ClientOffer) (acts : List Act) (hello : List Bytes) : Prop :=
  (∃ ch sh, W.clientHello offer none = some ch ∧ sh.kind = SERVER_HELLO ∧
     acts = [.sendPlain ch, .read sh, .hello false] ∧ hello = [ch, sh.encoded]) ∨
  (∃ ch1 hrr ch2 sh mh, W.clientHello offer none = some ch1 ∧ hrr.kind = SERVER_HELLO ∧ sh.kind = SERVER_HELLO ∧
     W.handshakeMessage MESSAGE_HASH (W.sha [ch1]) = some mh ∧
     acts = [.sendPlain ch1, .read hrr, .hello true, .sendPlain ch2, .read sh, .hello false] ∧
     hello = [mh, hrr.encoded, ch2, sh.encoded])

theorem agreeHello_some {offer share s ah s'} (h : agreeHello W offer share s = (some ah, s')) :
    ∃ acts, HelloPhase W offer acts ah.transcript ∧ s'.trace = s.trace ++ acts := by
  unfold agreeHello at h
  split at h
  · simp at h
  · rename_i encoded hch
    simp only at h
    split at h
    · simp at h
    · split at h
      · simp at h
      · rename_i reply s2 hn
        obtain ⟨tr, -, -⟩ := nextMessage_some hn
        have hk := nextMessage_kind hn
        split at h
        · simp at h
        · rename_i c peer s3 hc
          obtain ⟨rfl, -⟩ := checkServerHello_some hc
          obtain ⟨rfl, -, ht⟩ := agreeShare_some h
          refine ⟨_, Or.inl ⟨encoded, reply.message, hch, hk, rfl, ht⟩, ?_⟩
          simp [emit, tr]
        · rename_i c req cookie s3 hc
          obtain ⟨rfl, -⟩ := checkServerHello_some hc
          obtain ⟨ch2, sh, mh, hsk, hm, tr2, ht⟩ := retryHello_some h
          refine ⟨_, Or.inr ⟨encoded, reply.message, ch2, sh, mh, hch, hk, hsk, hm, rfl, ht⟩, ?_⟩
          simp [emit, tr, tr2]

theorem beginHandshake_some {sni protocol s p s'} (h : beginHandshake W sni protocol s = (some p, s')) :
    ∃ shared acts, HelloPhase W p.offer acts p.transcript ∧ s'.trace = s.trace ++ acts ∧
      handshakeSecrets W shared (W.sha p.transcript) = some p.secrets := by
  unfold beginHandshake at h
  split at h
  · simp only at h
    split at h
    · simp at h
    · rename_i ah s2 ha
      split at h
      · simp at h
      · rename_i secrets hs
        simp only [Prod.mk.injEq, Option.some.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨acts, hp, tr⟩ := agreeHello_some ha
        exact ⟨ah.shared, acts, hp, tr, hs⟩
  · simp at h

theorem finalizeSend_some {out cert msg rcv snt s sess s'}
    (h : finalizeSend W out cert msg rcv snt s = (some sess, s')) :
    sess = ⟨rcv, snt, 0⟩ ∧ ∃ p, s'.trace = s.trace ++ cert.toList.map (.sendRecord out .handshakeRecord) ++
      [.sendRecord p .handshakeRecord msg] ∧
      (cert = none → p = out) ∧ (∀ c, cert = some c → W.sendTlsRecord 0 out .handshakeRecord c = some p) := by
  unfold finalizeSend at h
  cases cert with
  | none =>
    simp only at h
    split at h
    · simp at h
    · simp only [Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, out, by simp [emit], fun _ => rfl, by simp⟩
  | some c =>
    simp only at h
    split at h
    · simp at h
    · rename_i p s2 hp
      simp only [Prod.mk.injEq] at hp
      obtain ⟨hp1, rfl⟩ := hp
      split at h
      · simp at h
      · simp only [Prod.mk.injEq, Option.some.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, p, by simp [emit], by simp, by simp [hp1]⟩

theorem finalize_some {secrets out cipher T req s sess s'}
    (h : finalize W secrets out cipher T req s = (some sess, s')) :
    ∃ cert : Option Bytes, ∃ mac msg traffic p,
      ((req = true ∧ ∃ c, W.emptyClientCertificate = some c ∧ cert = some c) ∨ (req = false ∧ cert = none)) ∧
      finishedMac W secrets.traffic.client (W.sha (T ++ cert.toList)) = some mac ∧
      applicationSecrets W secrets.handshake (W.sha T) = some traffic ∧
      W.handshakeMessage FINISHED mac = some msg ∧
      W.newProtection 2 traffic.server cipher = some sess.receiving ∧
      W.newProtection 3 traffic.client cipher = some sess.sending ∧
      s'.trace = s.trace ++ [.keys .application traffic.server, .keys .application traffic.client] ++
        cert.toList.map (.sendRecord out .handshakeRecord) ++ [.sendRecord p .handshakeRecord msg] ∧
      (cert = none → p = out) ∧ (∀ c, cert = some c → W.sendTlsRecord 0 out .handshakeRecord c = some p) := by
  unfold finalize at h
  simp only at h
  split at h
  · simp at h
  · rename_i cert hcert
    split at h
    · rename_i mac traffic hmac happ
      split at h
      · simp at h
      · rename_i msg hmsg
        split at h
        · rename_i rcv snt hr hs
          obtain ⟨rfl, p, tr, h1, h2⟩ := finalizeSend_some h
          refine ⟨cert, mac, msg, traffic, p, ?_, ?_, happ, hmsg, hr, hs, ?_, h1, h2⟩
          · cases req
            · simp at hcert; exact Or.inr ⟨rfl, hcert.symm⟩
            · simp at hcert
              obtain ⟨c, hc, rfl⟩ := hcert
              exact Or.inl ⟨rfl, c, hc, rfl⟩
          · cases cert <;> simpa using hmac
          · simp [tr, emit]
        · simp at h
    · simp at h

theorem authFinished_ok {p out verify T req s sess s'}
    (h : authFinished W p out verify T req s = (.ok sess, s')) :
    ∃ fin : Msg, ∃ s2 : St, fin.kind = FINISHED ∧
      finishedMac W p.secrets.traffic.server (W.sha (T ++ [verify.message.encoded])) = some fin.body ∧
      s2.trace = s.trace ++ [.read fin, .finished] ∧
      finalize W p.secrets out p.cipher (T ++ [verify.message.encoded] ++ [fin.encoded]) req s2 = (some sess, s') := by
  unfold authFinished at h
  split at h
  · simp at h
  · rename_i fm s1 hn
    obtain ⟨tr, -, -⟩ := nextMessage_some hn
    simp only at h
    split at h
    · simp at h
    · rename_i mac hmac
      split at h
      · simp at h
      · rename_i heq
        have hb : mac = fm.message.body := Classical.byContradiction heq
        split at h
        · rename_i sess' s3 hf
          simp only [Prod.mk.injEq, Except.ok.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨fm.message, emit .finished s1, nextMessage_kind hn, hb ▸ hmac, by simp [emit, tr], hf⟩
        · simp at h

theorem authVerify_ok {p out certificates leafKey T req s sess s'}
    (h : authVerify W p out certificates leafKey T req s = (.ok sess, s')) :
    ∃ verify : FlightMessage, ∃ scheme signature chosen s2, verify.message.kind = CERTIFICATE_VERIFY ∧
      W.certificateVerify verify.message.body = some (scheme, signature) ∧ W.signatureScheme scheme = some chosen ∧
      W.authentic leafKey chosen signature (W.sha (T ++ [certificates.message.encoded])) = true ∧
      s2.trace = s.trace ++ [.read verify.message, .verified] ∧
      authFinished W p out verify (T ++ [certificates.message.encoded]) req s2 = (.ok sess, s') := by
  unfold authVerify at h
  split at h
  · simp at h
  · rename_i vm s1 hn
    obtain ⟨tr, -, -⟩ := nextMessage_some hn
    simp only at h
    split at h
    · simp at h
    · rename_i scheme signature hcv
      split at h
      · simp at h
      · rename_i chosen hsc
        split at h
        · simp at h
        · split at h
          · simp at h
          · split at h
            · simp at h
            · rename_i hauth
              refine ⟨vm, scheme, signature, chosen, emit .verified s1, nextMessage_kind hn, hcv, hsc, ?_, ?_, h⟩
              · simpa using hauth
              · simp [emit, tr]

theorem authChain_ok {p out certificates T req s sess s'}
    (h : authChain W p out certificates T req s = (.ok sess, s')) :
    ∃ leaf rest leafKey, W.decodeCertificateChain certificates.message.body = .ok (leaf :: rest) ∧
      W.judge (leaf :: rest) = .accepted ∧ W.readCertificate leaf = some leafKey ∧
      authVerify W p out certificates leafKey T req s = (.ok sess, s') := by
  unfold authChain at h
  split at h
  · split at h <;> simp at h
  · rename_i chain hchain
    split at h <;> try simp at h
    rename_i hj
    split at h
    · simp at h
    · rename_i leaf rest
      split at h
      · simp at h
      · rename_i leafKey hl
        exact ⟨leaf, rest, leafKey, hchain, hj, hl, h⟩

theorem authenticate_ok {p s sess s'} (h : authenticateServer W p s = (.ok sess, s')) :
    ∃ incoming outgoing, ∃ ee certificates : FlightMessage, ∃ request : List Msg, ∃ s2 : St,
      W.newProtection 0 p.secrets.traffic.server p.cipher = some incoming ∧
      W.newProtection 1 p.secrets.traffic.client p.cipher = some outgoing ∧
      ee.message.kind = ENCRYPTED_EXTENSIONS ∧ W.checkEncryptedExtensions ee.message.body p.offer = none ∧
      certificates.message.kind = CERTIFICATE ∧
      (request = [] ∨ ∃ cr, request = [cr] ∧ cr.kind = CERTIFICATE_REQUEST ∧ W.checkCertificateRequest cr.body = none) ∧
      s2.trace = s.trace ++ [.keys .handshake p.secrets.traffic.server, .keys .handshake p.secrets.traffic.client,
        .read ee.message] ++ request.map .read ++ [.read certificates.message] ∧
      authChain W p outgoing certificates (p.transcript ++ [ee.message.encoded] ++ request.map (·.encoded))
        (!request.isEmpty) s2 = (.ok sess, s') := by
  unfold authenticateServer at h
  simp only at h
  split at h
  · rename_i incoming outgoing hi ho
    split at h
    · simp at h
    · rename_i ee s1 hn1
      obtain ⟨tr1, -, -⟩ := nextMessage_some hn1
      have hk1 := nextMessage_kind hn1
      split at h
      · simp at h
      · rename_i hext
        split at h
        · simp at h
        · rename_i cm s2 hn2
          obtain ⟨tr2, hk2, -⟩ := nextMessage_some hn2
          split at h
          · rename_i hcr
            split at h
            · simp at h
            · rename_i hreq
              split at h
              · simp at h
              · rename_i cert s3 hn3
                obtain ⟨tr3, -, -⟩ := nextMessage_some hn3
                refine ⟨incoming, outgoing, ee, cert, [cm.message], s3, hi, ho, hk1, hext, nextMessage_kind hn3,
                  Or.inr ⟨cm.message, rfl, hcr, hreq⟩, ?_, by simpa using h⟩
                simp [emit, tr1, tr2, tr3]
          · rename_i hcr
            have hk : cm.message.kind = CERTIFICATE := by
              rcases hk2 with hk | hk
              · exact hk
              · simp at hk; exact absurd hk.symm hcr
            refine ⟨incoming, outgoing, ee, cm, [], s2, hi, ho, hk1, hext, hk, Or.inl rfl, ?_, by simpa using h⟩
            simp [emit, tr1, tr2]
  · simp at h

/-! ### The key schedule against RFC 8446 section 7.1 -/

theorem deriveSecret_rfc {secret label T x} (h : deriveSecret W secret label (W.sha T) = some x) :
    Rfc.deriveSecret W secret label T = some x := by
  unfold deriveSecret at h
  split at h
  · simp at h
  · unfold Rfc.deriveSecret Rfc.hashLength
    split at h <;> simp_all [SHA256_BYTES]

theorem deriveSecret_empty {secret label x} (h : deriveSecret W secret label (W.sha []) = some x) :
    Rfc.deriveSecret W secret label [] = some x := deriveSecret_rfc h

theorem handshakeSecrets_rfc {shared T hs} (h : handshakeSecrets W shared (W.sha T) = some hs) :
    shared ≠ [] ∧ Rfc.handshakeSecret W shared = some hs.handshake ∧
      Rfc.deriveSecret W hs.handshake .cHs T = some hs.traffic.client ∧
      Rfc.deriveSecret W hs.handshake .sHs T = some hs.traffic.server := by
  unfold handshakeSecrets at h
  split at h
  · simp at h
  · rename_i hne
    simp only at h
    split at h
    · simp at h
    · rename_i initial hinit
      split at h
      · rename_i traffic htr
        simp only [Option.some.injEq] at h
        subst h
        unfold deriveTraffic at htr
        split at htr
        · rename_i c sv hc hs
          simp only [Option.some.injEq] at htr
          subst htr
          refine ⟨fun e => hne (by simp [e]), ?_, deriveSecret_rfc hc, deriveSecret_rfc hs⟩
          unfold Rfc.handshakeSecret Rfc.earlySecret Rfc.hkdfExtract
          rw [show Rfc.zero = zeroSecret from rfl, show W.hmac zeroSecret zeroSecret = extract W zeroSecret zeroSecret from rfl,
            deriveSecret_empty hinit]
          rfl
        · simp at htr
      · simp at h

theorem applicationSecrets_rfc {handshake T traffic} (h : applicationSecrets W handshake (W.sha T) = some traffic) :
    ∃ master, Rfc.masterSecret W handshake = some master ∧
      Rfc.deriveSecret W master .cAp T = some traffic.client ∧
      Rfc.deriveSecret W master .sAp T = some traffic.server := by
  unfold applicationSecrets at h
  split at h
  · simp at h
  · rename_i derived hd
    simp only at h
    unfold deriveTraffic at h
    split at h
    · rename_i c sv hc hs
      simp only [Option.some.injEq] at h
      subst h
      refine ⟨extract W derived zeroSecret, ?_, deriveSecret_rfc hc, deriveSecret_rfc hs⟩
      unfold Rfc.masterSecret
      rw [deriveSecret_empty hd]
      rfl
    · simp at h

theorem finishedMac_rfc {base T mac} (h : finishedMac W base (W.sha T) = some mac) :
    Rfc.verifyData W base T = some mac := by
  unfold finishedMac at h
  split at h
  · simp at h
  · unfold Rfc.verifyData Rfc.finishedKey Rfc.hashLength
    split at h <;> simp_all [SHA256_BYTES]

end Shapes

/-! ### A connected handshake -/

/-- **`handshake_connected`**: when the handshake returns a session, the
client sent and read exactly these messages, in this order (ClientHello,
ServerHello, or ClientHello, HelloRetryRequest, ClientHello, ServerHello; then
EncryptedExtensions, optionally CertificateRequest, Certificate,
CertificateVerify, Finished; then its own Certificate if one was requested and
its Finished), and:

* the handshake traffic secrets are RFC 8446 section 7.1's
  `Derive-Secret(Handshake Secret, "c hs traffic" / "s hs traffic",
  ClientHello...ServerHello)` (the transcript after a HelloRetryRequest starts
  with the `message_hash` message, section 4.4.1), and their record keys are
  installed before EncryptedExtensions is read;
* the CertificateVerify signature was checked, with the key of the accepted
  leaf certificate, over Transcript-Hash(ClientHello...Certificate);
* the server Finished equals `verify_data` from the server handshake traffic
  secret over ClientHello...CertificateVerify (section 4.4.4);
* the application traffic secrets are `Derive-Secret(Master Secret,
  "c ap traffic" / "s ap traffic", ClientHello...server Finished)`, and the
  session's record keys come from them; they are installed only after both
  checks (the order of the trace);
* the client Finished is `verify_data` from the client handshake traffic
  secret over ClientHello...server Finished, and its client Certificate if
  one was requested, sent under the client handshake key. -/
theorem handshake_connected {W : World} {sni protocol records sess s}
    (h : handshake W sni protocol records = (.ok sess, s)) :
    ∃ (offer : ClientOffer) (helloActs : List Act) (hello : List Bytes)
      (shared hs cHs sHs master cAp sAp : Bytes) (cipher : RecordCipher)
      (ee cert cv fin : Msg) (request : List Msg) (clientCert : List Bytes)
      (leafKey chosen : Nat) (signature mac clientFinished : Bytes) (incoming outgoing protector : Nat),
      HelloPhase W offer helloActs hello ∧
      s.trace = helloActs ++ [.keys .handshake sHs, .keys .handshake cHs, .read ee] ++ request.map .read ++
        [.read cert, .read cv, .verified, .read fin, .finished, .keys .application sAp, .keys .application cAp] ++
        clientCert.map (.sendRecord outgoing .handshakeRecord) ++ [.sendRecord protector .handshakeRecord clientFinished] ∧
      ee.kind = ENCRYPTED_EXTENSIONS ∧ cert.kind = CERTIFICATE ∧ cv.kind = CERTIFICATE_VERIFY ∧ fin.kind = FINISHED ∧
      (request = [] ∨ ∃ cr, request = [cr] ∧ cr.kind = CERTIFICATE_REQUEST) ∧
      shared ≠ [] ∧ Rfc.handshakeSecret W shared = some hs ∧
      Rfc.deriveSecret W hs .cHs hello = some cHs ∧ Rfc.deriveSecret W hs .sHs hello = some sHs ∧
      W.newProtection 0 sHs cipher = some incoming ∧ W.newProtection 1 cHs cipher = some outgoing ∧
      (∃ leaf rest, W.decodeCertificateChain cert.body = .ok (leaf :: rest) ∧ W.judge (leaf :: rest) = .accepted ∧
        W.readCertificate leaf = some leafKey) ∧
      (∃ scheme, W.certificateVerify cv.body = some (scheme, signature) ∧ W.signatureScheme scheme = some chosen) ∧
      W.authentic leafKey chosen signature
        (W.sha (hello ++ [ee.encoded] ++ request.map (·.encoded) ++ [cert.encoded])) = true ∧
      Rfc.verifyData W sHs (hello ++ [ee.encoded] ++ request.map (·.encoded) ++ [cert.encoded] ++ [cv.encoded]) =
        some fin.body ∧
      Rfc.masterSecret W hs = some master ∧
      Rfc.deriveSecret W master .cAp
        (hello ++ [ee.encoded] ++ request.map (·.encoded) ++ [cert.encoded] ++ [cv.encoded] ++ [fin.encoded]) = some cAp ∧
      Rfc.deriveSecret W master .sAp
        (hello ++ [ee.encoded] ++ request.map (·.encoded) ++ [cert.encoded] ++ [cv.encoded] ++ [fin.encoded]) = some sAp ∧
      W.newProtection 2 sAp cipher = some sess.receiving ∧ W.newProtection 3 cAp cipher = some sess.sending ∧
      Rfc.verifyData W cHs
        (hello ++ [ee.encoded] ++ request.map (·.encoded) ++ [cert.encoded] ++ [cv.encoded] ++ [fin.encoded] ++
          clientCert) = some mac ∧
      W.handshakeMessage FINISHED mac = some clientFinished ∧
      ((request = [] ∧ clientCert = [] ∧ protector = outgoing) ∨
       (request ≠ [] ∧ ∃ c, W.emptyClientCertificate = some c ∧ clientCert = [c] ∧
          W.sendTlsRecord 0 outgoing .handshakeRecord c = some protector)) := by
  unfold handshake at h
  split at h
  · simp at h
  · rename_i p s1 hb
    obtain ⟨shared, helloActs, hp, tr1, hsec⟩ := beginHandshake_some hb
    obtain ⟨hne, hhs, hc, hs⟩ := handshakeSecrets_rfc hsec
    obtain ⟨incoming, outgoing, ee, certificates, request, s2, hi, ho, hee, -, hcert, hreq, tr2, h⟩ :=
      authenticate_ok h
    obtain ⟨leaf, rest, leafKey, hchain, hjudge, hleaf, h⟩ := authChain_ok h
    obtain ⟨verify, scheme, signature, chosen, s3, hcv, hcvb, hsch, hauth, tr3, h⟩ := authVerify_ok h
    obtain ⟨fin, s4, hfin, hmac, tr4, h⟩ := authFinished_ok h
    obtain ⟨cert, mac, msg, traffic, protector, hcertc, hcmac, happ, hmsg, hrcv, hsnd, tr5, hp1, hp2⟩ :=
      finalize_some h
    obtain ⟨master, hms, hcap, hsap⟩ := applicationSecrets_rfc happ
    refine ⟨p.offer, helloActs, p.transcript, shared, p.secrets.handshake, p.secrets.traffic.client,
      p.secrets.traffic.server, master, traffic.client, traffic.server, p.cipher, ee.message, certificates.message,
      verify.message, fin, request, cert.toList, leafKey, chosen, signature, mac, msg, incoming, outgoing, protector,
      hp, ?_, hee, hcert, hcv, hfin, ?_, hne, hhs, hc, hs, hi, ho, ⟨leaf, rest, hchain, hjudge, hleaf⟩,
      ⟨scheme, hcvb, hsch⟩, hauth, finishedMac_rfc hmac, hms, hcap, hsap, hrcv, hsnd, finishedMac_rfc hcmac, hmsg, ?_⟩
    · rw [tr5, tr4, tr3, tr2, tr1]; simp
    · rcases hreq with rfl | ⟨cr, rfl, hk, -⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨cr, rfl, hk⟩
    · rcases hreq with rfl | ⟨cr, rfl, -, -⟩
      · rcases hcertc with ⟨hr, -⟩ | ⟨-, rfl⟩
        · simp at hr
        · exact Or.inl ⟨rfl, rfl, hp1 rfl⟩
      · rcases hcertc with ⟨-, c, hc, rfl⟩ | ⟨hr, -⟩
        · exact Or.inr ⟨by simp, c, hc, rfl, hp2 c rfl⟩
        · simp at hr

/-! ### Every run conforms to the RFC 8446 client state machine -/

section Fine
variable {W : World}

theorem live_ne {q : Q} (h1 : q ≠ .mustAbort) (h2 : q ≠ .aborted) : Live q := ⟨h1, h2⟩

macro "live" : tactic => `(tactic| exact live_ne (by simp) (by simp))

theorem helloPhase_mrun {offer acts hello} (hp : HelloPhase W offer acts hello) : mrun .start acts = some .waitEE := by
  rcases hp with ⟨ch, sh, -, hk, rfl, -⟩ | ⟨ch1, hrr, ch2, sh, mh, -, hk1, hk2, -, rfl, -⟩
  · simp [mrun, mstep, allowed, advance, hk]
  · simp [mrun, mstep, allowed, advance, hk1, hk2]

theorem checkServerHello_none {body offer s s'} (h : checkServerHello W body offer s = (none, s')) :
    ∃ f, s' = sendHelloAlert f s := by
  unfold checkServerHello at h
  split at h
  · simp at h
  · simp only [Prod.mk.injEq] at h; exact ⟨_, h.2.symm⟩

theorem agreeShare_fine {lk peer c t s r s'} {q : Q} (hr : Reach s q) (hl : Live q)
    (h : agreeShare W lk peer c t s = (r, s')) : Fine s' := by
  unfold agreeShare agreeTail at h
  repeat' split at h
  all_goals (simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; first | exact fine_alert hr hl _ | exact fine_of hr hl)

theorem retryHello_fine {original firstKey cipher requested cookie first retryMessage s r s'}
    (hr : Reach s .retried) (h : retryHello W original firstKey cipher requested cookie first retryMessage s = (r, s')) :
    Fine s' := by
  unfold retryHello at h
  simp only at h
  split at h
  · simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact fine_alert hr (by live) _
  · split at h
    · rename_i second compressed _ _
      have hr1 := reach_emit (a := .sendPlain second) hr (neutral_sendPlain (by live) _)
      split at h
      · simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact fine_of hr1 (by live)
      · split at h
        · rename_i s2 hn; simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
          exact nextMessage_none (by live) hr1 hn
        · rename_i reply s2 hn
          obtain ⟨hr2, -⟩ := nextMessage_reach (by live) (by intro k; simp [allowed]) hr1 hn
          simp only [advance] at hr2
          split at h
          · rename_i s3 hc; simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
            obtain ⟨f, rfl⟩ := checkServerHello_none hc
            exact fine_helloAlert hr2 (by live) f
          · rename_i s3 hc; simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
            obtain ⟨rfl, -⟩ := checkServerHello_some hc
            have hr3 := reach_emit (a := .hello true) (q' := .mustAbort) hr2 (by simp [mstep])
            exact ⟨.aborted, reach_emit hr3 (by simp [mstep, alertDescription]), by simp⟩
          · rename_i chosen share s3 hc
            obtain ⟨rfl, -⟩ := checkServerHello_some hc
            have hr3 := reach_emit (a := .hello false) (q' := .waitEE) hr2 (by simp [mstep])
            split at h
            · simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact fine_alert hr3 (by live) _
            · exact agreeShare_fine hr3 (by live) h
    · simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact fine_alert hr (by live) _

theorem agreeHello_fine {offer share s r s'} (hr : Reach s .start) (h : agreeHello W offer share s = (r, s')) :
    Fine s' := by
  unfold agreeHello at h
  split at h
  · simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact fine_alert hr (by live) _
  · rename_i encoded _
    have hr1 := reach_emit (a := .sendPlain encoded) hr (neutral_sendPlain (by live) _)
    simp only at h
    split at h
    · simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact fine_of hr1 (by live)
    · split at h
      · rename_i s2 hn; simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
        exact nextMessage_none (by live) hr1 hn
      · rename_i reply s2 hn
        obtain ⟨hr2, -⟩ := nextMessage_reach (by live) (by intro k; simp [allowed]) hr1 hn
        simp only [advance] at hr2
        split at h
        · rename_i s3 hc; simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
          obtain ⟨f, rfl⟩ := checkServerHello_none hc
          exact fine_helloAlert hr2 (by live) f
        · rename_i c peer s3 hc
          obtain ⟨rfl, -⟩ := checkServerHello_some hc
          exact agreeShare_fine (reach_emit (a := .hello false) (q' := .waitEE) hr2 (by simp [mstep])) (by live) h
        · rename_i c req cookie s3 hc
          obtain ⟨rfl, -⟩ := checkServerHello_some hc
          exact retryHello_fine (reach_emit (a := .hello true) (q' := .retried) hr2 (by simp [mstep])) h

theorem beginHandshake_reach {sni protocol s p s'} (hr : Reach s .start)
    (h : beginHandshake W sni protocol s = (some p, s')) : Reach s' .waitEE := by
  obtain ⟨-, acts, hp, tr, -⟩ := beginHandshake_some h
  have := reach_emits hr (helloPhase_mrun hp)
  unfold Reach at *; rw [tr]; exact this

theorem beginHandshake_fine {sni protocol s r s'} (hr : Reach s .start)
    (h : beginHandshake W sni protocol s = (r, s')) : Fine s' := by
  unfold beginHandshake at h
  split at h
  · simp only at h
    split at h
    · rename_i s2 ha; simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact agreeHello_fine hr ha
    · rename_i ah s2 ha
      obtain ⟨acts, hp, tr⟩ := agreeHello_some ha
      have hr2 : Reach s2 .waitEE := by
        have := reach_emits hr (helloPhase_mrun hp)
        unfold Reach at *; rw [tr]; exact this
      split at h
      · simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact fine_alert hr2 (by live) _
      · simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact fine_of hr2 (by live)
  · simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact fine_alert hr (by live) _

theorem finalizeSend_fine {out cert msg rcv snt s r s'} {q : Q} (hr : Reach s q) (hl : Live q)
    (h : finalizeSend W out cert msg rcv snt s = (r, s')) : Fine s' := by
  unfold finalizeSend at h
  cases cert with
  | none =>
    simp only at h
    have hr1 := reach_emit (a := .sendRecord out .handshakeRecord msg) hr (neutral_sendRecord hl _ _ _)
    split at h <;> (simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact fine_of hr1 hl)
  | some c =>
    simp only at h
    have hr1 := reach_emit (a := .sendRecord out .handshakeRecord c) hr (neutral_sendRecord hl _ _ _)
    split at h
    · rename_i s2 hp; simp only [Prod.mk.injEq] at hp h; obtain ⟨-, rfl⟩ := hp; obtain ⟨-, rfl⟩ := h
      exact fine_of hr1 hl
    · rename_i p s2 hp; simp only [Prod.mk.injEq] at hp; obtain ⟨-, rfl⟩ := hp
      have hr2 := reach_emit (a := .sendRecord p .handshakeRecord msg) hr1 (neutral_sendRecord hl _ _ _)
      split at h <;> (simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact fine_of hr2 hl)

theorem reach_keys_app {s : St} (hr : Reach s (.connected true true)) (x : Bytes) :
    Reach (emit (.keys .application x) s) (.connected true true) := reach_emit hr (by simp [mstep])

theorem finalize_fine {secrets out cipher T req s r s'} (hr : Reach s (.connected true true))
    (h : finalize W secrets out cipher T req s = (r, s')) : Fine s' := by
  unfold finalize at h
  simp only at h
  split at h
  · simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact fine_alert hr (by live) _
  · split at h
    · split at h
      · simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact fine_alert hr (by live) _
      · split at h
        · exact finalizeSend_fine (reach_keys_app (reach_keys_app hr _) _) (by live) h
        · simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
          exact fine_alert (reach_keys_app (reach_keys_app hr _) _) (by live) _
    · simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact fine_alert hr (by live) _

theorem authFinished_fine {p out verify T req s r s'} (hr : Reach s (.waitFinished true))
    (h : authFinished W p out verify T req s = (r, s')) : Fine s' := by
  unfold authFinished at h
  split at h
  · rename_i s1 hn; simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact nextMessage_none (by live) hr hn
  · rename_i fm s1 hn
    obtain ⟨hr1, -⟩ := nextMessage_reach (by live) (by intro k; simp [allowed]) hr hn
    simp only [advance] at hr1
    simp only at h
    split at h
    · simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact fine_alert hr1 (by live) _
    · split at h
      · simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact fine_alert hr1 (by live) _
      · have hr2 := reach_emit (a := .finished) (q' := .connected true true) hr1 (by simp [mstep])
        split at h
        · rename_i hf; simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact finalize_fine hr2 hf
        · rename_i hf; simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact finalize_fine hr2 hf

theorem authVerify_fine {p out certificates leafKey T req s r s'} (hr : Reach s .waitCV)
    (h : authVerify W p out certificates leafKey T req s = (r, s')) : Fine s' := by
  unfold authVerify at h
  split at h
  · rename_i s1 hn; simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact nextMessage_none (by live) hr hn
  · rename_i vm s1 hn
    obtain ⟨hr1, -⟩ := nextMessage_reach (by live) (by intro k; simp [allowed]) hr hn
    simp only [advance] at hr1
    simp only at h
    split at h
    · simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact fine_alert hr1 (by live) _
    · split at h
      · simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact fine_alert hr1 (by live) _
      · split at h
        · simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact fine_abandon hr1 (by live)
        · split at h
          · simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact fine_abandon hr1 (by live)
          · split at h
            · simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact fine_alert hr1 (by live) _
            · exact authFinished_fine (reach_emit (a := .verified) (q' := .waitFinished true) hr1 (by simp [mstep])) h

theorem authChain_fine {p out certificates T req s r s'} (hr : Reach s .waitCV)
    (h : authChain W p out certificates T req s = (r, s')) : Fine s' := by
  unfold authChain at h
  split at h
  · split at h <;> (simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact fine_alert hr (by live) _)
  · split at h
    all_goals first
      | (simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact fine_alert hr (by live) _)
      | (simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact fine_abandon hr (by live))
      | skip
    split at h
    · simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact fine_alert hr (by live) _
    · split at h
      · simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact fine_alert hr (by live) _
      · exact authVerify_fine hr h

theorem authenticate_fine {p s r s'} (hr : Reach s .waitEE) (h : authenticateServer W p s = (r, s')) : Fine s' := by
  unfold authenticateServer at h
  simp only at h
  have hr0 := reach_emit (a := .keys .handshake p.secrets.traffic.client) (q' := .waitEE)
    (reach_emit (a := .keys .handshake p.secrets.traffic.server) (q' := .waitEE) hr (by simp [mstep])) (by simp [mstep])
  split at h
  · split at h
    · rename_i s1 hn; simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact nextMessage_none (by live) hr0 hn
    · rename_i ee s1 hn
      obtain ⟨hr1, -⟩ := nextMessage_reach (by live) (by intro k; simp [allowed]) hr0 hn
      simp only [advance] at hr1
      split at h
      · simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact fine_helloAlert hr1 (by live) _
      · split at h
        · rename_i s2 hn2; simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
          exact nextMessage_none (by live) hr1 hn2
        · rename_i cm s2 hn2
          obtain ⟨hr2, -⟩ := nextMessage_reach (by live)
            (by intro k; simp [allowed, CERTIFICATE, CERTIFICATE_REQUEST]; omega) hr1 hn2
          split at h
          · rename_i hcr
            simp only [advance, hcr, ite_true] at hr2
            split at h
            · simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact fine_helloAlert hr2 (by live) _
            · split at h
              · rename_i s3 hn3; simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
                exact nextMessage_none (by live) hr2 hn3
              · rename_i cert s3 hn3
                obtain ⟨hr3, -⟩ := nextMessage_reach (by live) (by intro k; simp [allowed]) hr2 hn3
                simp only [advance] at hr3
                exact authChain_fine hr3 h
          · rename_i hcr
            simp only [advance, hcr, ite_false] at hr2
            exact authChain_fine hr2 h
  · simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact fine_alert hr0 (by live) _

/-- **`handshake_conforms`**: every run of the handshake, whatever the peer
sends and whatever the callees return, follows the RFC 8446 client state
machine (`mstep`): each message it accepts has a type the current state
allows; a message of any other type, or a second HelloRetryRequest, is
answered with unexpected_message and nothing more; the handshake record keys
are installed between ServerHello and EncryptedExtensions; the server Finished
is accepted only after a verified CertificateVerify; and the application
record keys are installed only after both checks. -/
theorem handshake_conforms (W : World) (sni protocol : Option Bytes) (records : List RecordRead) :
    Conforms (handshake W sni protocol records).2.trace := by
  have h0 : Reach ⟨records, []⟩ .start := rfl
  unfold handshake
  split
  · rename_i s1 hb; exact beginHandshake_fine h0 hb
  · rename_i p s1 hb; exact authenticate_fine (beginHandshake_reach h0 hb) (by rfl)

end Fine

/-- A connected run ends in the state machine's CONNECTED state with both
checks done. -/
theorem handshake_connected_state {W : World} {sni protocol records sess s}
    (h : handshake W sni protocol records = (.ok sess, s)) : mrun .start s.trace = some (.connected true true) := by
  obtain ⟨offer, acts, hello, _, _, _, _, _, _, _, _, ee, cert, cv, fin, request, clientCert, _, _, _, _, _, _, _, _,
    hp, tr, hee, hcert, hcv, hfin, hreq, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcc⟩ :=
    handshake_connected h
  rw [tr]
  simp only [mrun_append, helloPhase_mrun hp, Option.bind_some]
  rcases hreq with rfl | ⟨cr, rfl, hk⟩ <;> rcases hcc with ⟨h1, rfl, -⟩ | ⟨h1, c, -, rfl, -⟩ <;>
    simp_all [mrun, mstep, allowed, advance, CERTIFICATE, CERTIFICATE_REQUEST]

#print axioms nextMessage_kind
#print axioms nextMessage_none
#print axioms deriveSecret_rfc
#print axioms handshakeSecrets_rfc
#print axioms applicationSecrets_rfc
#print axioms finishedMac_rfc
#print axioms handshake_connected
#print axioms handshake_conforms
#print axioms handshake_connected_state

end NetCrypto.TlsHandshake
