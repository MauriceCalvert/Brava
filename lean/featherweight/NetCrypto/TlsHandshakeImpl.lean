/-!
The TLS 1.3 client handshake of `NetTlsClient` and the key schedule of
`NetTlsKeys` (finding #2233), transcribed statement by statement from the
Brava source. `tools/check_tls_handshake.py` pins the transcribed statements
and constants (`NetCrypto/TlsHandshakeSource.lean`); the proofs are in
`NetCrypto/TlsHandshakeProof.lean`.

Transcribed:
* `NetTlsClient`: `begin_handshake`, `agree_hello`, `retry_hello`,
  `check_server_hello`, `send_hello_alert`, `agree_share`, `next_message`,
  `authenticate_server`, `abandon_at_deadline`, `finalize`;
* `NetTlsKeys`: `extract`, `handshake_secrets`, `application_secrets`,
  `finished_mac`, `derive_secret`, `derive_traffic`, `zero_secret`;
* `NetTlsSocket.alert_description`.

Reading of the source:
* bytes are `List Nat`; a transcript is the list of the encoded handshake
  messages in order, and `a & b` on transcripts is `++`. The hash
  (`sha_256`) is an abstract function `World.sha` of that list: the claims are
  about which messages are hashed at which point, not about SHA-256 (proved
  in `Sha256Impl`). `sha_256("")` is `sha []`.
* `hmac_256`, `expand_label` (HKDF-Expand-Label, proved with HMAC in
  `HmacImpl`) and every other callee that is not transcribed (the message
  codecs, certificate path validation, signature verification, record
  protection, the ECDHE agreement and entropy) is a field of `World`, so
  every theorem holds for every behaviour of these functions. A callee
  called at several points with different effects (entropy, the clock) has
  one field per call point.
* the records `receive_or_abandon` returns are the list `St.records`, taken
  in order (an exhausted list reads as `RecordInputStopped`); this covers
  every order and content the peer and the network can produce.
* `read_handshake` (the reassembly of messages from records) is the field
  `readHandshake` over an abstract reader state; `next_message` itself is
  transcribed.
* a callee whose result depends on the connection or on resources, not
  only on its arguments (`send_plain_handshake`, `send_tls_record`,
  `new_protection`, the clock), takes the index of its call point as an
  extra argument, so its results at different call points are independent.
* effects are recorded in `St.trace`: each alert the code sends (its
  description octet), `abandon_connection`, each handshake message sent,
  and each `new_protection` call (the secret the record keys come from,
  tagged with the stage of its call point). The trace also holds ghost
  entries, which are not Brava statements: `read m` where `next_message`
  sees a complete message `m` (before checking its type), `hello r` when a
  ServerHello is classified (`r`: HelloRetryRequest), `verified` after the
  CertificateVerify signature check passes, and `finished` after the server
  Finished MAC check passes.
* a panic (resource exhaustion, cancellation) ends the handshake without a
  connection (`negotiate_tls` shuts the transport down and the panic goes
  on), so it is not modelled: the theorems are about runs that return.
  `judge_chain` and `check_signature` hold a `try ... when panic(failure)`
  handler (#2156); on the success path each returns its callee's value
  (`judge`, `authentic`), and the handler only abandons the connection and
  re-raises the panic, so it belongs to the unmodelled panic paths.
* `constant_time_equal` on two digests is equality of their octets
  (`RsaProof.constantTimeEqual_beq`, mutant H2).
-/
namespace NetCrypto.TlsHandshake

abbrev Bytes := List Nat

/-! ### Constants -/

/-- Handshake message types (RFC 8446 section 4, `NetTlsHandshakeWire`). -/
def SERVER_HELLO : Nat := 2
def ENCRYPTED_EXTENSIONS : Nat := 8
def CERTIFICATE : Nat := 11
def CERTIFICATE_REQUEST : Nat := 13
def CERTIFICATE_VERIFY : Nat := 15
def FINISHED : Nat := 20
def MESSAGE_HASH : Nat := 254
def MAX_HANDSHAKE_RECORDS : Nat := 4 + 64 * 1024
def MAX_FLIGHT_RECORDS : Nat := MAX_HANDSHAKE_RECORDS + 2
def ALERT_DESCRIPTION_INDEX : Nat := 2
def CLOSE_NOTIFY_ALERT : Nat := 0
/-- Alert descriptions (RFC 8446 section 6). -/
def BAD_CERTIFICATE : Nat := 42
def CERTIFICATE_UNKNOWN : Nat := 46
def UNKNOWN_CA : Nat := 48
def DECRYPT_ERROR : Nat := 51
def PROTOCOL_VERSION : Nat := 70
def MISSING_EXTENSION : Nat := 109
def UNSUPPORTED_EXTENSION : Nat := 110
def INTERNAL_ERROR : Nat := 80
def UNEXPECTED_MESSAGE : Nat := 10
def BAD_RECORD_MAC : Nat := 20
def RECORD_OVERFLOW : Nat := 22
def ILLEGAL_PARAMETER : Nat := 47
def DECODE_ERROR : Nat := 50
def SHA256_BYTES : Nat := 32

/-! ### Types -/

inductive RecordAlert
  | unexpectedMessage | badMac | overflow | decodeError | illegalParameter
  deriving DecidableEq

/-- `NetTlsSocket.alert_description`. -/
def alertDescription : RecordAlert → Nat
  | .unexpectedMessage => UNEXPECTED_MESSAGE
  | .badMac => BAD_RECORD_MAC
  | .overflow => RECORD_OVERFLOW
  | .decodeError => DECODE_ERROR
  | .illegalParameter => ILLEGAL_PARAMETER

inductive HelloFailure
  | decodeError | illegalParameter | protocolVersion | missingExtension | unsupportedExtension
  deriving DecidableEq

inductive KeyGroup | x25519 | p256
  deriving DecidableEq

inductive RecordCipher | aes128Gcm | chacha20Poly1305
  deriving DecidableEq

structure KeyShare where
  named : KeyGroup
  publicKey : Bytes

structure PrivateShare where
  offer : KeyShare
  secret : Bytes

structure ClientOffer where
  random : Bytes
  sessionId : Bytes
  serverName : Option Bytes
  applicationProtocol : Option Bytes
  shares : List KeyShare

inductive HelloChoice
  | serverHello (cipher : RecordCipher) (share : KeyShare)
  | helloRetry (cipher : RecordCipher) (requested : Option KeyGroup) (cookie : Option Bytes)

/-- `HandshakeMessage`: its type, body and encoding (header and body). -/
structure Msg where
  kind : Nat
  body : Bytes
  encoded : Bytes

inductive HandshakeStep
  | more (next : Nat)
  | ready (message : Msg) (remainder : Bytes)
  | invalid

inductive RecordContent | changeCipherSpec | alertRecord | handshakeRecord | applicationRecord
  deriving DecidableEq

structure InnerRecord where
  content : RecordContent
  message : Bytes

/-- `TlsRecordRead`; a record's `next` is the protector after it. -/
inductive RecordRead
  | received (plaintext : InnerRecord) (next : Option Nat)
  | stopped
  | alertFailure (reason : RecordAlert)

inductive ChainFailure | decodeError | illegalParameter | unsupportedExtension

/-- `NetPkix.CertificateDecision`. -/
inductive Decision
  | accepted | malformed | rejectedIdentity | rejected | untrusted | pathLimit | timedOut

inductive Failure | handshakeFailed | certificateRejected
  deriving DecidableEq

structure Session where
  receiving : Nat
  sending : Nat
  peerUpdates : Nat

/-- The key-schedule labels (`NetTlsKeys` private constants; `text` is pinned). -/
inductive Label | derived | cHs | sHs | cAp | sAp | finished
  deriving DecidableEq

def Label.text : Label → String
  | .derived => "derived"
  | .cHs => "c hs traffic"
  | .sHs => "s hs traffic"
  | .cAp => "c ap traffic"
  | .sAp => "s ap traffic"
  | .finished => "finished"

/-- The stage of a `new_protection` call point. -/
inductive Stage | handshake | application
  deriving DecidableEq

/-- What the client does, in order (see the module comment for the ghost entries). -/
inductive Act
  | alert (description : Nat)
  | abandon
  | sendPlain (message : Bytes)
  | sendRecord (protector : Nat) (content : RecordContent) (payload : Bytes)
  | keys (stage : Stage) (secret : Bytes)
  | read (message : Msg)
  | hello (retry : Bool)
  | verified
  | finished

/-- The callees that are not transcribed (see the module comment). -/
structure World where
  sha : List Bytes → Bytes
  hmac : Bytes → Bytes → Bytes
  expandLabel : Bytes → Label → Bytes → Nat → Option Bytes
  share : Option PrivateShare
  random : Option Bytes
  sessionId : Option Bytes
  retryShare : KeyGroup → Option PrivateShare
  x25519Agree : Bytes → Bytes → Option Bytes
  p256Domain : Option Nat
  validPublicKey : Nat → Bytes → Bool
  p256Agree : Nat → Bytes → Bytes → Option Bytes
  clientHello : ClientOffer → Option Bytes → Option Bytes
  handshakeMessage : Nat → Bytes → Option Bytes
  decodeServerChoice : Bytes → ClientOffer → Except HelloFailure HelloChoice
  checkEncryptedExtensions : Bytes → ClientOffer → Option HelloFailure
  checkCertificateRequest : Bytes → Option HelloFailure
  decodeCertificateChain : Bytes → Except ChainFailure (List Bytes)
  judge : List Bytes → Decision
  rejectionAlert : List Bytes → Nat
  readCertificate : Bytes → Option Nat
  certificateVerify : Bytes → Option (Nat × Bytes)
  signatureScheme : Nat → Option Nat
  authentic : Nat → Nat → Bytes → Bytes → Bool
  emptyClientCertificate : Option Bytes
  startHandshake : Nat
  readHandshake : Nat → Bytes → HandshakeStep
  /-- `new_protection` at call point `i` (0, 1: the handshake keys; 2, 3: the application keys). -/
  newProtection : Nat → Bytes → RecordCipher → Option Nat
  /-- `send_plain_handshake` at call point `i` (0: the first ClientHello; 1: the second). -/
  sendPlainHandshake : Nat → Bytes → Bool
  /-- `send_tls_record` at call point `i` (0: the client Certificate; 1: the client Finished). -/
  sendTlsRecord : Nat → Nat → RecordContent → Bytes → Option Nat
  /-- `Clock.remaining(deadline) == Time.ZERO_DURATION` at check point `i`. -/
  expired : Nat → Bool

structure St where
  records : List RecordRead
  trace : List Act

def emit (a : Act) (s : St) : St := { s with trace := s.trace ++ [a] }

/-- `receive_or_abandon`: the next record. -/
def receive (s : St) : RecordRead × St :=
  match s.records with
  | [] => (.stopped, s)
  | r :: rs => (r, { s with records := rs })

/-- `get(s, i)`, 1-based. -/
def getAt (s : Bytes) (i : Nat) : Option Nat := if 1 ≤ i then s[i - 1]? else none

/-! ### `NetTlsKeys` -/

structure TrafficSecrets where
  client : Bytes
  server : Bytes

structure HandshakeSecrets where
  handshake : Bytes
  traffic : TrafficSecrets

section Keys
variable (W : World)

def zeroSecret : Bytes := List.replicate SHA256_BYTES 0

def extract (salt inputKey : Bytes) : Bytes := W.hmac salt inputKey

def deriveSecret (secret : Bytes) (label : Label) (hash : Bytes) : Option Bytes :=
  if hash.length ≠ SHA256_BYTES then none
  else match W.expandLabel secret label hash SHA256_BYTES with
    | some output => some output
    | none => none

def deriveTraffic (secret : Bytes) (clientLabel serverLabel : Label) (hash : Bytes) : Option TrafficSecrets :=
  match deriveSecret W secret clientLabel hash, deriveSecret W secret serverLabel hash with
  | some client, some server => some ⟨client, server⟩
  | _, _ => none

def handshakeSecrets (sharedKey helloHash : Bytes) : Option HandshakeSecrets :=
  if sharedKey.length = 0 then none
  else
    let early := extract W zeroSecret zeroSecret
    match deriveSecret W early .derived (W.sha []) with
    | none => none
    | some initial =>
      let handshake := extract W initial sharedKey
      match deriveTraffic W handshake .cHs .sHs helloHash with
      | some traffic => some ⟨handshake, traffic⟩
      | none => none

def applicationSecrets (handshake serverFinishedHash : Bytes) : Option TrafficSecrets :=
  match deriveSecret W handshake .derived (W.sha []) with
  | none => none
  | some derived =>
    let master := extract W derived zeroSecret
    deriveTraffic W master .cAp .sAp serverFinishedHash

def finishedMac (baseSecret transcriptHash : Bytes) : Option Bytes :=
  if transcriptHash.length ≠ SHA256_BYTES then none
  else match W.expandLabel baseSecret .finished [] SHA256_BYTES with
    | some key => some (W.hmac key transcriptHash)
    | none => none

end Keys

/-! ### RFC 8446 section 7.1, from the RFC alone

`HKDF-Extract(salt, IKM)` is `HMAC-Hash(salt, IKM)` (RFC 5869 section 2.2);
`Derive-Secret(Secret, Label, Messages) = HKDF-Expand-Label(Secret, Label,
Transcript-Hash(Messages), Hash.length)`; an absent secret (the PSK) is the
0-value, `Hash.length` zero octets; the `finished_key` is
`HKDF-Expand-Label(BaseKey, "finished", "", Hash.length)` and `verify_data`
is `HMAC(finished_key, Transcript-Hash(...))` (section 4.4.4). -/
namespace Rfc
variable (W : World)

def hashLength : Nat := 32
def zero : Bytes := List.replicate hashLength 0
def hkdfExtract (salt ikm : Bytes) : Bytes := W.hmac salt ikm
def deriveSecret (secret : Bytes) (label : Label) (messages : List Bytes) : Option Bytes :=
  W.expandLabel secret label (W.sha messages) hashLength
def earlySecret : Bytes := hkdfExtract W zero zero
def handshakeSecret (ecdhe : Bytes) : Option Bytes :=
  (deriveSecret W (earlySecret W) .derived []).map (fun salt => hkdfExtract W salt ecdhe)
def masterSecret (handshake : Bytes) : Option Bytes :=
  (deriveSecret W handshake .derived []).map (fun salt => hkdfExtract W salt zero)
def finishedKey (base : Bytes) : Option Bytes := W.expandLabel base .finished [] hashLength
def verifyData (base : Bytes) (messages : List Bytes) : Option Bytes :=
  (finishedKey W base).map (fun key => W.hmac key (W.sha messages))

end Rfc

/-! ### `NetTlsClient` -/

structure FlightCursor where
  buffered : Bytes
  protection : Option Nat

structure FlightMessage where
  message : Msg
  cursor : FlightCursor

structure AgreedHello where
  cipher : RecordCipher
  shared : Bytes
  transcript : List Bytes

structure PreparedHandshake where
  offer : ClientOffer
  cipher : RecordCipher
  transcript : List Bytes
  secrets : HandshakeSecrets

section Client
variable (W : World)

/-- `send_record_alert` and `send_fatal_alert`: the alert sent. -/
def alert (description : Nat) (s : St) : St := emit (.alert description) s

/-- `send_hello_alert`. -/
def sendHelloAlert (failure : HelloFailure) (s : St) : St :=
  match failure with
  | .decodeError => alert (alertDescription .decodeError) s
  | .illegalParameter => alert (alertDescription .illegalParameter) s
  | .protocolVersion => alert PROTOCOL_VERSION s
  | .missingExtension => alert MISSING_EXTENSION s
  | .unsupportedExtension => alert UNSUPPORTED_EXTENSION s

/-- The `for _ in 1..MAX_FLIGHT_RECORDS` loop of `next_message` (`fuel`
iterations left), with its variables `reader`, `fragment`, `protection`,
`partial`. -/
def nextLoop (sending : Option Nat) (expected : Nat) (alternative : Option Nat) :
    Nat → Nat → Bytes → Option Nat → Bool → St → Option FlightMessage × St
  | 0, _, _, _, _, s => (none, alert (alertDescription .unexpectedMessage) s)
  | fuel + 1, reader, fragment, protection, part, s =>
    match W.readHandshake reader fragment with
    | .invalid => (none, alert (alertDescription .decodeError) s)
    | .ready message remainder =>
      let s := emit (.read message) s
      let keyBoundary := expected = SERVER_HELLO ∨ expected = FINISHED
      let allowed := message.kind = expected ∨ alternative = some message.kind
      if ¬allowed ∨ (keyBoundary ∧ remainder.length ≠ 0) then
        (none, alert (alertDescription .unexpectedMessage) s)
      else (some ⟨message, ⟨remainder, protection⟩⟩, s)
    | .more next =>
      let part := part || decide (fragment.length > 0)
      match receive s with
      | (.alertFailure reason, s) => (none, alert (alertDescription reason) s)
      | (.stopped, s) => (none, s)
      | (.received incoming nextProtection, s) =>
        match incoming.content with
        | .changeCipherSpec =>
          if part then (none, alert (alertDescription .unexpectedMessage) s)
          else nextLoop sending expected alternative fuel next [] protection part s
        | .handshakeRecord =>
          nextLoop sending expected alternative fuel next incoming.message nextProtection part s
        | .alertRecord =>
          if getAt incoming.message ALERT_DESCRIPTION_INDEX = some CLOSE_NOTIFY_ALERT then
            (none, emit .abandon s)
          else (none, s)
        | .applicationRecord => (none, alert (alertDescription .unexpectedMessage) s)

/-- `next_message`. -/
def nextMessage (previous : FlightCursor) (sending : Option Nat) (expected : Nat) (alternative : Option Nat)
    (s : St) : Option FlightMessage × St :=
  nextLoop W sending expected alternative MAX_FLIGHT_RECORDS W.startHandshake previous.buffered
    previous.protection false s

/-- `check_server_hello`. -/
def checkServerHello (body : Bytes) (offer : ClientOffer) (s : St) : Option HelloChoice × St :=
  match W.decodeServerChoice body offer with
  | .ok choice => (some choice, s)
  | .error failure => (none, sendHelloAlert failure s)

/-- The end of `agree_share`, from `if not shared?`. -/
def agreeTail (cipher : RecordCipher) (transcript : List Bytes) (shared : Option Bytes) (s : St) :
    Option AgreedHello × St :=
  match shared with
  | none => (none, alert INTERNAL_ERROR s)
  | some shared => (some ⟨cipher, shared, transcript⟩, s)

/-- `agree_share`. -/
def agreeShare (localKey : PrivateShare) (peer : KeyShare) (cipher : RecordCipher) (transcript : List Bytes)
    (s : St) : Option AgreedHello × St :=
  if localKey.offer.named ≠ peer.named then (none, alert (alertDescription .illegalParameter) s)
  else
    match peer.named with
    | .x25519 =>
      match W.x25519Agree localKey.secret peer.publicKey with
      | none => (none, alert (alertDescription .illegalParameter) s)
      | some shared => agreeTail cipher transcript (some shared) s
    | .p256 =>
      match W.p256Domain with
      | none => (none, alert INTERNAL_ERROR s)
      | some domain =>
        if !W.validPublicKey domain peer.publicKey then (none, alert (alertDescription .illegalParameter) s)
        else agreeTail cipher transcript (W.p256Agree domain localKey.secret peer.publicKey) s

/-- `retry_hello`. -/
def retryHello (original : ClientOffer) (firstKey : PrivateShare) (cipher : RecordCipher)
    (requested : Option KeyGroup) (cookie : Option Bytes) (first retryMessage : Bytes) (s : St) :
    Option AgreedHello × St :=
  let localShare : Option PrivateShare :=
    match requested with
    | some group => W.retryShare group
    | none => some firstKey
  match localShare with
  | none => (none, alert INTERNAL_ERROR s)
  | some localShare =>
    let offer : ClientOffer := { original with shares := [localShare.offer] }
    match W.clientHello offer cookie, W.handshakeMessage MESSAGE_HASH (W.sha [first]) with
    | some second, some compressed =>
      let s := emit (.sendPlain second) s
      if !W.sendPlainHandshake 1 second then (none, s)
      else
        match nextMessage W ⟨[], none⟩ none SERVER_HELLO none s with
        | (none, s) => (none, s)
        | (some reply, s) =>
          match checkServerHello W reply.message.body offer s with
          | (none, s) => (none, s)
          | (some (.helloRetry _ _ _), s) =>
            (none, alert (alertDescription .unexpectedMessage) (emit (.hello true) s))
          | (some (.serverHello chosen share), s) =>
            let s := emit (.hello false) s
            if chosen ≠ cipher then (none, alert (alertDescription .illegalParameter) s)
            else agreeShare W localShare share cipher [compressed, retryMessage, second, reply.message.encoded] s
    | _, _ => (none, alert INTERNAL_ERROR s)

/-- `agree_hello`. -/
def agreeHello (offer : ClientOffer) (localShare : PrivateShare) (s : St) : Option AgreedHello × St :=
  match W.clientHello offer none with
  | none => (none, alert INTERNAL_ERROR s)
  | some encoded =>
    let s := emit (.sendPlain encoded) s
    if !W.sendPlainHandshake 0 encoded then (none, s)
    else
      match nextMessage W ⟨[], none⟩ none SERVER_HELLO none s with
      | (none, s) => (none, s)
      | (some reply, s) =>
        match checkServerHello W reply.message.body offer s with
        | (none, s) => (none, s)
        | (some (.serverHello cipher share), s) =>
          agreeShare W localShare share cipher [encoded, reply.message.encoded] (emit (.hello false) s)
        | (some (.helloRetry cipher requested cookie), s) =>
          retryHello W offer localShare cipher requested cookie encoded reply.message.encoded
            (emit (.hello true) s)

/-- `begin_handshake`. -/
def beginHandshake (sni protocol : Option Bytes) (s : St) : Option PreparedHandshake × St :=
  match W.share, W.random, W.sessionId with
  | some share, some random, some sessionId =>
    let offer : ClientOffer := ⟨random, sessionId, sni, protocol, [share.offer]⟩
    match agreeHello W offer share s with
    | (none, s) => (none, s)
    | (some hello, s) =>
      match handshakeSecrets W hello.shared (W.sha hello.transcript) with
      | none => (none, alert INTERNAL_ERROR s)
      | some secrets => (some ⟨offer, hello.cipher, hello.transcript, secrets⟩, s)
  | _, _, _ => (none, alert INTERNAL_ERROR s)

/-- The client Certificate of `finalize` (`if certificate?`), then its Finished. -/
def finalizeSend (outgoing : Nat) (certificate : Option Bytes) (message : Bytes) (received sent : Nat)
    (s : St) : Option Session × St :=
  let first : Option Nat × St :=
    match certificate with
    | none => (some outgoing, s)
    | some c => (W.sendTlsRecord 0 outgoing .handshakeRecord c, emit (.sendRecord outgoing .handshakeRecord c) s)
  match first with
  | (none, s) => (none, s)
  | (some protection, s) =>
    let s := emit (.sendRecord protection .handshakeRecord message) s
    match W.sendTlsRecord 1 protection .handshakeRecord message with
    | none => (none, s)
    | some _ => (some ⟨received, sent, 0⟩, s)

/-- `finalize`. -/
def finalize (secrets : HandshakeSecrets) (outgoing : Nat) (cipher : RecordCipher) (transcript : List Bytes)
    (requested : Bool) (s : St) : Option Session × St :=
  let serverHash := W.sha transcript
  let certificate : Option (Option Bytes) :=
    if requested then W.emptyClientCertificate.map some else some none
  match certificate with
  | none => (none, alert INTERNAL_ERROR s)
  | some certificate =>
    let clientHash := match certificate with
      | some c => W.sha (transcript ++ [c])
      | none => serverHash
    match finishedMac W secrets.traffic.client clientHash, applicationSecrets W secrets.handshake serverHash with
    | some mac, some traffic =>
      match W.handshakeMessage FINISHED mac with
      | none => (none, alert INTERNAL_ERROR s)
      | some message =>
        let s := emit (.keys .application traffic.client) (emit (.keys .application traffic.server) s)
        match W.newProtection 2 traffic.server cipher, W.newProtection 3 traffic.client cipher with
        | some received, some sent => finalizeSend W outgoing certificate message received sent s
        | _, _ => (none, alert INTERNAL_ERROR s)
    | _, _ => (none, alert INTERNAL_ERROR s)

/-- `authenticate_server` from `next_message(..., FINISHED, ...)` on. -/
def authFinished (handshake : PreparedHandshake) (outgoing : Nat) (verify : FlightMessage) (transcript : List Bytes)
    (requested : Bool) (s : St) : Except Failure Session × St :=
  match nextMessage W verify.cursor (some outgoing) FINISHED none s with
  | (none, s) => (.error .handshakeFailed, s)
  | (some finished, s) =>
    let transcript := transcript ++ [verify.message.encoded]
    match finishedMac W handshake.secrets.traffic.server (W.sha transcript) with
    | none => (.error .handshakeFailed, alert INTERNAL_ERROR s)
    | some serverMac =>
      if serverMac ≠ finished.message.body then (.error .handshakeFailed, alert DECRYPT_ERROR s)
      else
        match finalize W handshake.secrets outgoing handshake.cipher (transcript ++ [finished.message.encoded])
            requested (emit .finished s) with
        | (some completed, s) => (.ok completed, s)
        | (none, s) => (.error .handshakeFailed, s)

/-- `authenticate_server` from `next_message(..., CERTIFICATE_VERIFY, ...)` on. -/
def authVerify (handshake : PreparedHandshake) (outgoing : Nat) (certificates : FlightMessage) (leafKey : Nat)
    (transcript : List Bytes) (requested : Bool) (s : St) : Except Failure Session × St :=
  match nextMessage W certificates.cursor (some outgoing) CERTIFICATE_VERIFY none s with
  | (none, s) => (.error .handshakeFailed, s)
  | (some verify, s) =>
    let transcript := transcript ++ [certificates.message.encoded]
    match W.certificateVerify verify.message.body with
    | none => (.error .handshakeFailed, alert (alertDescription .decodeError) s)
    | some (scheme, signature) =>
      match W.signatureScheme scheme with
      | none => (.error .handshakeFailed, alert (alertDescription .illegalParameter) s)
      | some chosen =>
        if W.expired 0 then (.error .handshakeFailed, emit .abandon s)
        else
          let authentic := W.authentic leafKey chosen signature (W.sha transcript)
          if W.expired 1 then (.error .handshakeFailed, emit .abandon s)
          else if !authentic then (.error .handshakeFailed, alert DECRYPT_ERROR s)
          else authFinished W handshake outgoing verify transcript requested (emit .verified s)

/-- `authenticate_server` from `decode_certificate_chain` on. -/
def authChain (handshake : PreparedHandshake) (outgoing : Nat) (certificates : FlightMessage)
    (transcript : List Bytes) (requested : Bool) (s : St) : Except Failure Session × St :=
  match W.decodeCertificateChain certificates.message.body with
  | .error failure =>
    match failure with
    | .decodeError => (.error .certificateRejected, alert (alertDescription .decodeError) s)
    | .illegalParameter => (.error .handshakeFailed, alert (alertDescription .illegalParameter) s)
    | .unsupportedExtension => (.error .handshakeFailed, alert UNSUPPORTED_EXTENSION s)
  | .ok chain =>
    match W.judge chain with
    | .timedOut => (.error .handshakeFailed, emit .abandon s)
    | .untrusted => (.error .certificateRejected, alert UNKNOWN_CA s)
    | .malformed | .rejectedIdentity => (.error .certificateRejected, alert BAD_CERTIFICATE s)
    | .rejected => (.error .certificateRejected, alert (W.rejectionAlert chain) s)
    | .pathLimit => (.error .certificateRejected, alert CERTIFICATE_UNKNOWN s)
    | .accepted =>
      match chain with
      | [] => (.error .certificateRejected, alert INTERNAL_ERROR s)
      | leaf :: _ =>
        match W.readCertificate leaf with
        | none => (.error .handshakeFailed, alert INTERNAL_ERROR s)
        | some leafKey => authVerify W handshake outgoing certificates leafKey transcript requested s

/-- `authenticate_server`. -/
def authenticateServer (handshake : PreparedHandshake) (s : St) : Except Failure Session × St :=
  let secrets := handshake.secrets
  let s := emit (.keys .handshake secrets.traffic.client) (emit (.keys .handshake secrets.traffic.server) s)
  match W.newProtection 0 secrets.traffic.server handshake.cipher,
      W.newProtection 1 secrets.traffic.client handshake.cipher with
  | some incoming, some outgoing =>
    match nextMessage W ⟨[], some incoming⟩ (some outgoing) ENCRYPTED_EXTENSIONS none s with
    | (none, s) => (.error .handshakeFailed, s)
    | (some extensions, s) =>
      match W.checkEncryptedExtensions extensions.message.body handshake.offer with
      | some failure => (.error .handshakeFailed, sendHelloAlert failure s)
      | none =>
        match nextMessage W extensions.cursor (some outgoing) CERTIFICATE (some CERTIFICATE_REQUEST) s with
        | (none, s) => (.error .handshakeFailed, s)
        | (some certificates, s) =>
          let transcript := handshake.transcript ++ [extensions.message.encoded]
          if certificates.message.kind = CERTIFICATE_REQUEST then
            match W.checkCertificateRequest certificates.message.body with
            | some failure => (.error .handshakeFailed, sendHelloAlert failure s)
            | none =>
              let transcript := transcript ++ [certificates.message.encoded]
              match nextMessage W certificates.cursor (some outgoing) CERTIFICATE none s with
              | (none, s) => (.error .handshakeFailed, s)
              | (some certificates, s) => authChain W handshake outgoing certificates transcript true s
          else authChain W handshake outgoing certificates transcript false s
  | _, _ => (.error .handshakeFailed, alert INTERNAL_ERROR s)

/-- `establish_tls` after the server name: `begin_handshake`, then
`authenticate_server`, from a state with no trace yet. -/
def handshake (sni protocol : Option Bytes) (records : List RecordRead) : Except Failure Session × St :=
  match beginHandshake W sni protocol ⟨records, []⟩ with
  | (none, s) => (.error .handshakeFailed, s)
  | (some prepared, s) => authenticateServer W prepared s

end Client

/-! ### RFC 8446 client state machine (appendix A.1) as a monitor of the trace

`WAIT_SH` is `start` (and `retried` after a HelloRetryRequest); a
ServerHello read in `WAIT_SH` waits for its classification (`hello1`,
`hello2`). A second HelloRetryRequest must be answered with
unexpected_message (section 4.1.4). Any message whose type the state does not
allow must be answered with unexpected_message and nothing else
(`mustAbort`, then `aborted`). The record keys of the handshake secrets are
installed between the ServerHello and EncryptedExtensions, the server
Finished is checked only after a verified CertificateVerify, and the
application keys are installed only after both checks. -/
inductive Q
  | start | hello1 | retried | hello2 | waitEE | waitCertCR | waitCert | waitCV
  | waitFinished (verified : Bool)
  | connected (verified finished : Bool)
  | mustAbort | aborted
  deriving DecidableEq

/-- The message types a state allows (no PSK, no 0-RTT). -/
def allowed : Q → List Nat
  | .start => [SERVER_HELLO]
  | .retried => [SERVER_HELLO]
  | .waitEE => [ENCRYPTED_EXTENSIONS]
  | .waitCertCR => [CERTIFICATE, CERTIFICATE_REQUEST]
  | .waitCert => [CERTIFICATE]
  | .waitCV => [CERTIFICATE_VERIFY]
  | .waitFinished _ => [FINISHED]
  | _ => []

def advance : Q → Nat → Q
  | .start, _ => .hello1
  | .retried, _ => .hello2
  | .waitEE, _ => .waitCertCR
  | .waitCertCR, k => if k = CERTIFICATE_REQUEST then .waitCert else .waitCV
  | .waitCert, _ => .waitCV
  | .waitCV, _ => .waitFinished false
  | .waitFinished v, _ => .connected v false
  | q, _ => q

def mstep : Q → Act → Option Q
  | .aborted, _ => none
  | .mustAbort, .alert d => if d = UNEXPECTED_MESSAGE then some .aborted else none
  | .mustAbort, _ => none
  | q, .read m => if m.kind ∈ allowed q then some (advance q m.kind) else some .mustAbort
  | .hello1, .hello r => some (if r then .retried else .waitEE)
  | .hello2, .hello r => some (if r then .mustAbort else .waitEE)
  | _, .hello _ => none
  | .waitFinished false, .verified => some (.waitFinished true)
  | _, .verified => none
  | .connected v false, .finished => some (.connected v true)
  | _, .finished => none
  | .waitEE, .keys .handshake _ => some .waitEE
  | _, .keys .handshake _ => none
  | .connected true true, .keys .application _ => some (.connected true true)
  | _, .keys .application _ => none
  | q, _ => some q

def mrun (q : Q) (trace : List Act) : Option Q := trace.foldlM mstep q

/-- A trace the monitor accepts and that does not stop owing an unexpected_message alert. -/
def Conforms (trace : List Act) : Prop := ∃ q, mrun .start trace = some q ∧ q ≠ .mustAbort

end NetCrypto.TlsHandshake
