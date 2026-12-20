"""Check the TLS 1.3 client handshake against NetCrypto/TlsHandshakeImpl.lean (#2233).

The checker reads the Brava sources of the transcribed functions, requires
their statements to be the pinned ones, checks every constant the model uses
(message types, alert descriptions, limits, the key-schedule labels) and
writes NetCrypto/TlsHandshakeSource.lean stating that each constant is the
model's (`rfl`). The model is a hand transcription of the pinned statements;
any change to a transcribed statement or constant fails this checker or the
generated file.

Transcribed (whole bodies):
  NetTlsClient  begin_handshake, agree_hello, retry_hello, check_server_hello,
                send_hello_alert, agree_share, next_message,
                authenticate_server, judge_chain, abandon_at_deadline,
                check_signature, finalize
  NetTlsKeys    extract, zero_secret, derive_secret, derive_traffic,
                handshake_secrets, application_secrets, finished_mac
  NetTlsSocket  alert_description

Panic handlers. `judge_chain` and `check_signature` wrap their one call in
`try ... when panic(failure) abandon_connection(...); panic failure end try`
(#2156). The model does not cover panics: on the success path each returns
its callee's value unchanged (`World.judge`, `World.authentic`); the handler
only abandons the connection and re-raises, so no handshake continues after
it. The handlers are pinned like every other statement.

Usage (from lean/featherweight):
  python tools/check_tls_handshake.py ../.. NetCrypto/TlsHandshakeSource.lean [--compare]
"""
import re
import sys
from pathlib import Path

from check_p256_core import body, require, statements

CLIENT = "standard_source/NetTlsClient/net_tls_client.brava"
KEYS = "standard_source/NetTlsKeys/net_tls_keys.brava"
SOCKET = "standard_source/NetTlsSocket/net_tls_socket.brava"
WIRE = "standard_source/NetTlsHandshakeWire/net_tls_handshake_wire.brava"
FILES = [CLIENT, KEYS, SOCKET, WIRE]

PINNED = {
    (CLIENT, "begin_handshake"): [
        "share: @PrivateShare = new_share(X25519)",
        "random: @List(Byte) = network_entropy()",
        "session_id: @List(Byte) = network_entropy()",
        "if not share? or not random? or not session_id?",
        "send_fatal_alert(lease, NONE, INTERNAL_ERROR, deadline)",
        "return NONE",
        "end if",
        "offer: ClientOffer = ClientOffer(random = random, session_id = session_id, server_name = sni, application_protocol = protocol, shares = List(share.offer))",
        "hello: @AgreedHello = agree_hello(lease, offer, share, deadline)",
        "if not hello?",
        "return NONE",
        "end if",
        "secrets: @HandshakeSecrets = handshake_secrets(hello.shared, sha_256(hello.transcript))",
        "if not secrets?",
        "send_fatal_alert(lease, NONE, INTERNAL_ERROR, deadline)",
        "return NONE",
        "end if",
        "return PreparedHandshake(offer = offer, cipher = hello.cipher, transcript = hello.transcript, secrets = secrets)",
    ],
    (CLIENT, "agree_hello"): [
        "encoded: @List(Byte) = client_hello(offer, NONE)",
        "if not encoded?",
        "send_fatal_alert(lease, NONE, INTERNAL_ERROR, deadline)",
        "return NONE",
        "end if",
        "if not send_plain_handshake(lease, encoded, deadline)",
        "return NONE",
        "end if",
        "empty: List(Byte) = List()",
        "cursor: FlightCursor = FlightCursor(buffered = empty, protection = NONE)",
        "reply: @FlightMessage = next_message(lease, cursor, NONE, SERVER_HELLO, NONE, deadline)",
        "if not reply?",
        "return NONE",
        "end if",
        "parsed: @HelloChoice = check_server_hello(lease, reply.message.body, offer, deadline)",
        "if not parsed?",
        "return NONE",
        "end if",
        "choice: HelloChoice = parsed",
        "case choice is",
        "when ServerHello",
        "return agree_share(lease, local_share, choice.share, choice.cipher, encoded & reply.message.encoded, deadline)",
        "when HelloRetry",
        "return retry_hello(lease, offer, local_share, choice.cipher, choice.requested_group, choice.cookie, encoded, reply.message.encoded, deadline)",
        "end case",
    ],
    (CLIENT, "retry_hello"): [
        "local_share: @PrivateShare = first_key",
        "if requested?",
        "local_share = new_share(requested)",
        "end if",
        "if not local_share?",
        "send_fatal_alert(lease, NONE, INTERNAL_ERROR, deadline)",
        "return NONE",
        "end if",
        "offer: ClientOffer = ClientOffer(random = original.random, session_id = original.session_id, server_name = original.server_name, application_protocol = original.application_protocol, shares = List(local_share.offer))",
        "second: @List(Byte) = client_hello(offer, cookie)",
        "compressed: @List(Byte) = handshake_message(MESSAGE_HASH, sha_256(first).bytes)",
        "if not second? or not compressed?",
        "send_fatal_alert(lease, NONE, INTERNAL_ERROR, deadline)",
        "return NONE",
        "end if",
        "if not send_plain_handshake(lease, second, deadline)",
        "return NONE",
        "end if",
        "empty: List(Byte) = List()",
        "cursor: FlightCursor = FlightCursor(buffered = empty, protection = NONE)",
        "reply: @FlightMessage = next_message(lease, cursor, NONE, SERVER_HELLO, NONE, deadline)",
        "if not reply?",
        "return NONE",
        "end if",
        "parsed: @HelloChoice = check_server_hello(lease, reply.message.body, offer, deadline)",
        "if not parsed?",
        "return NONE",
        "end if",
        "choice: HelloChoice = parsed",
        "case choice is",
        "when HelloRetry",
        "send_record_alert(lease, NONE, RecordUnexpectedMessage, deadline)",
        "return NONE",
        "when ServerHello",
        "if choice.cipher <> cipher",
        "send_record_alert(lease, NONE, RecordIllegalParameter, deadline)",
        "return NONE",
        "end if",
        "transcript: List(Byte) = compressed & retry_message & second & reply.message.encoded",
        "return agree_share(lease, local_share, choice.share, cipher, transcript, deadline)",
        "end case",
    ],
    (CLIENT, "check_server_hello"): [
        "checked: Result(HelloChoice, HelloFailure) = decode_server_choice(body, offer)",
        "case checked is",
        "when Ok",
        "return checked.value",
        "when Err",
        "send_hello_alert(lease, NONE, checked.error, deadline)",
        "return NONE",
        "end case",
    ],
    (CLIENT, "send_hello_alert"): [
        "case failure is",
        "when HelloDecodeError",
        "send_record_alert(lease, protector, RecordDecodeError, deadline)",
        "when HelloIllegalParameter",
        "send_record_alert(lease, protector, RecordIllegalParameter, deadline)",
        "when HelloProtocolVersion",
        "send_fatal_alert(lease, protector, PROTOCOL_VERSION, deadline)",
        "when HelloMissingExtension",
        "send_fatal_alert(lease, protector, MISSING_EXTENSION, deadline)",
        "when HelloUnsupportedExtension",
        "send_fatal_alert(lease, protector, UNSUPPORTED_EXTENSION, deadline)",
        "end case",
    ],
    (CLIENT, "agree_share"): [
        "if local_key.offer.named <> peer.named",
        "send_record_alert(lease, NONE, RecordIllegalParameter, deadline)",
        "return NONE",
        "end if",
        "shared: @List(Byte) = NONE",
        "case peer.named is",
        "when X25519",
        "shared = x25519_agree(local_key.secret, peer.public_key)",
        "if not shared?",
        "send_record_alert(lease, NONE, RecordIllegalParameter, deadline)",
        "return NONE",
        "end if",
        "when P256",
        "domain: @P256Domain = p256_domain()",
        "if not domain?",
        "send_fatal_alert(lease, NONE, INTERNAL_ERROR, deadline)",
        "return NONE",
        "end if",
        "if not valid_public_key(domain, peer.public_key)",
        "send_record_alert(lease, NONE, RecordIllegalParameter, deadline)",
        "return NONE",
        "end if",
        "shared = p256_agree(domain, local_key.secret, peer.public_key)",
        "end case",
        "if not shared?",
        "send_fatal_alert(lease, NONE, INTERNAL_ERROR, deadline)",
        "return NONE",
        "end if",
        "return AgreedHello(cipher = cipher, shared = shared, transcript = transcript)",
    ],
    (CLIENT, "next_message"): [
        "reader: HandshakeReader = start_handshake()",
        "fragment: List(Byte) = previous.buffered",
        "protection: @RecordProtector = previous.protection",
        "partial: Boolean = FALSE",
        "for _ in 1..MAX_FLIGHT_RECORDS",
        "state: HandshakeStep = read_handshake(reader, fragment)",
        "case state is",
        "when InvalidHandshakeFrame",
        "send_record_alert(lease, sending, RecordDecodeError, deadline)",
        "return NONE",
        "when HandshakeReady",
        "key_boundary: Boolean = expected == SERVER_HELLO or expected == FINISHED",
        "allowed: Boolean = state.message.kind == expected or",
        "(alternative? and state.message.kind == alternative)",
        "if (not allowed) or (key_boundary and count(state.remainder) <> 0)",
        "send_record_alert(lease, sending, RecordUnexpectedMessage, deadline)",
        "return NONE",
        "end if",
        "cursor: FlightCursor = FlightCursor(buffered = state.remainder, protection = protection)",
        "return FlightMessage(message = state.message, cursor = cursor)",
        "when HandshakeMore",
        "reader = state.next",
        "partial = partial or count(fragment) > 0",
        "end case",
        "received: TlsRecordRead = receive_or_abandon(lease, protection, WriteSide(sending = sending, during_handshake = TRUE), deadline)",
        "case received is",
        "when RecordAlertFailure",
        "send_record_alert(lease, sending, received.reason, deadline)",
        "return NONE",
        "when RecordInputStopped",
        "return NONE",
        "when RecordReceived",
        "incoming: TlsRecord = received.value",
        "case incoming.plaintext.content is",
        "when ChangeCipherSpec",
        "if partial",
        "send_record_alert(lease, sending, RecordUnexpectedMessage, deadline)",
        "return NONE",
        "end if",
        "fragment = List()",
        "when HandshakeRecord",
        "protection = incoming.next",
        "fragment = incoming.plaintext.message",
        "when AlertRecord",
        "description: @Byte = get(incoming.plaintext.message, ALERT_DESCRIPTION_INDEX)",
        "if description? and description == CLOSE_NOTIFY_ALERT",
        "abandon_connection(lease, WriteSide(sending = sending, during_handshake = FALSE))",
        "end if",
        "return NONE",
        "when ApplicationRecord",
        "send_record_alert(lease, sending, RecordUnexpectedMessage, deadline)",
        "return NONE",
        "end case",
        "end case",
        "end for",
        "send_record_alert(lease, sending, RecordUnexpectedMessage, deadline)",
        "return NONE",
    ],
    (CLIENT, "authenticate_server"): [
        "secrets: HandshakeSecrets = handshake.secrets",
        "incoming: @RecordProtector = new_protection(secrets.traffic.server, handshake.cipher)",
        "outgoing: @RecordProtector = new_protection(secrets.traffic.client, handshake.cipher)",
        "if not incoming? or not outgoing?",
        "send_fatal_alert(lease, NONE, INTERNAL_ERROR, deadline)",
        "return Result.Err(error = TlsHandshakeFailed)",
        "end if",
        "empty: List(Byte) = List()",
        "cursor: FlightCursor = FlightCursor(buffered = empty, protection = incoming)",
        "extensions: @FlightMessage = next_message(lease, cursor, outgoing, ENCRYPTED_EXTENSIONS, NONE, deadline)",
        "if not extensions?",
        "return Result.Err(error = TlsHandshakeFailed)",
        "end if",
        "extension_failure: @HelloFailure = check_encrypted_extensions(extensions.message.body, handshake.offer)",
        "if extension_failure?",
        "send_hello_alert(lease, outgoing, extension_failure, deadline)",
        "return Result.Err(error = TlsHandshakeFailed)",
        "end if",
        "certificates: @FlightMessage = next_message(lease, extensions.cursor, outgoing, CERTIFICATE, CERTIFICATE_REQUEST, deadline)",
        "if not certificates?",
        "return Result.Err(error = TlsHandshakeFailed)",
        "end if",
        "transcript: List(Byte) = handshake.transcript & extensions.message.encoded",
        "client_certificate_requested: Boolean = certificates.message.kind == CERTIFICATE_REQUEST",
        "if client_certificate_requested",
        "request_failure: @HelloFailure = check_certificate_request(certificates.message.body)",
        "if request_failure?",
        "send_hello_alert(lease, outgoing, request_failure, deadline)",
        "return Result.Err(error = TlsHandshakeFailed)",
        "end if",
        "transcript = transcript & certificates.message.encoded",
        "certificates = next_message(lease, certificates.cursor, outgoing, CERTIFICATE, NONE, deadline)",
        "end if",
        "if not certificates?",
        "return Result.Err(error = TlsHandshakeFailed)",
        "end if",
        "decoded: Result(List(List(Byte)), ChainFailure) = decode_certificate_chain(certificates.message.body)",
        "chain: List(List(Byte)) = List()",
        "case decoded is",
        "when Ok",
        "chain = decoded.value",
        "when Err",
        "case decoded.error is",
        "when ChainDecodeError",
        "send_record_alert(lease, outgoing, RecordDecodeError, deadline)",
        "return Result.Err(error = TlsCertificateRejected)",
        "when ChainIllegalParameter",
        "send_record_alert(lease, outgoing, RecordIllegalParameter, deadline)",
        "when ChainUnsupportedExtension",
        "send_fatal_alert(lease, outgoing, UNSUPPORTED_EXTENSION, deadline)",
        "end case",
        "return Result.Err(error = TlsHandshakeFailed)",
        "end case",
        "decision: CertificateDecision = judge_chain(lease, outgoing, chain, trust, identity, utc, deadline)",
        "case decision is",
        "when CertificateAccepted",
        "when ValidationTimedOut",
        "return Result.Err(error = abandon_at_deadline(lease, outgoing))",
        "when UntrustedCertificate",
        "send_fatal_alert(lease, outgoing, UNKNOWN_CA, deadline)",
        "return Result.Err(error = TlsCertificateRejected)",
        "when MalformedCertificate | RejectedIdentity",
        "send_fatal_alert(lease, outgoing, BAD_CERTIFICATE, deadline)",
        "return Result.Err(error = TlsCertificateRejected)",
        "when RejectedCertificate",
        "send_fatal_alert(lease, outgoing, rejection_alert(chain, utc), deadline)",
        "return Result.Err(error = TlsCertificateRejected)",
        "when PathLimitReached",
        "send_fatal_alert(lease, outgoing, CERTIFICATE_UNKNOWN, deadline)",
        "return Result.Err(error = TlsCertificateRejected)",
        "end case",
        "checked_chain: List(List(Byte)) = chain",
        "if count(checked_chain) < 1",
        "send_fatal_alert(lease, outgoing, INTERNAL_ERROR, deadline)",
        "return Result.Err(error = TlsCertificateRejected)",
        "end if",
        "leaf: @Certificate = read_certificate(checked_chain[1])",
        "if not leaf?",
        "send_fatal_alert(lease, outgoing, INTERNAL_ERROR, deadline)",
        "return Result.Err(error = TlsHandshakeFailed)",
        "end if",
        "verify: @FlightMessage = next_message(lease, certificates.cursor, outgoing, CERTIFICATE_VERIFY, NONE, deadline)",
        "if not verify?",
        "return Result.Err(error = TlsHandshakeFailed)",
        "end if",
        "transcript = transcript & certificates.message.encoded",
        "fields: @SignatureMessage = certificate_verify(verify.message.body)",
        "if not fields?",
        "send_record_alert(lease, outgoing, RecordDecodeError, deadline)",
        "return Result.Err(error = TlsHandshakeFailed)",
        "end if",
        "scheme: @VerificationScheme = signature_scheme(fields.scheme)",
        "if not scheme?",
        "send_record_alert(lease, outgoing, RecordIllegalParameter, deadline)",
        "return Result.Err(error = TlsHandshakeFailed)",
        "end if",
        "if Clock.remaining(deadline) == Time.ZERO_DURATION",
        "return Result.Err(error = abandon_at_deadline(lease, outgoing))",
        "end if",
        "authentic: Boolean = check_signature(lease, outgoing, leaf.public_key, scheme, fields.signature, sha_256(transcript))",
        "if Clock.remaining(deadline) == Time.ZERO_DURATION",
        "return Result.Err(error = abandon_at_deadline(lease, outgoing))",
        "end if",
        "if not authentic",
        "send_fatal_alert(lease, outgoing, DECRYPT_ERROR, deadline)",
        "return Result.Err(error = TlsHandshakeFailed)",
        "end if",
        "finished: @FlightMessage = next_message(lease, verify.cursor, outgoing, FINISHED, NONE, deadline)",
        "if not finished?",
        "return Result.Err(error = TlsHandshakeFailed)",
        "end if",
        "transcript = transcript & verify.message.encoded",
        "server_mac: @Digest = finished_mac(secrets.traffic.server, sha_256(transcript))",
        "if not server_mac?",
        "send_fatal_alert(lease, outgoing, INTERNAL_ERROR, deadline)",
        "return Result.Err(error = TlsHandshakeFailed)",
        "end if",
        "if not constant_time_equal(server_mac, Digest(bytes = finished.message.body))",
        "send_fatal_alert(lease, outgoing, DECRYPT_ERROR, deadline)",
        "return Result.Err(error = TlsHandshakeFailed)",
        "end if",
        "completed: @TlsSession = finalize(lease, secrets, outgoing, handshake.cipher, transcript & finished.message.encoded, client_certificate_requested, deadline)",
        "if completed?",
        "return Result.Ok(value = completed)",
        "end if",
        "return Result.Err(error = TlsHandshakeFailed)",
    ],
    (CLIENT, "judge_chain"): [
        "try",
        "return verify_server_chain_until(chain, trust.anchors, trust.distrusted, identity, utc, deadline)",
        "when panic(failure)",
        "abandon_connection(lease, WriteSide(sending = outgoing, during_handshake = TRUE))",
        "panic failure",
        "end try",
    ],
    (CLIENT, "abandon_at_deadline"): [
        "abandon_connection(lease, WriteSide(sending = outgoing, during_handshake = TRUE))",
        "return TlsHandshakeFailed",
    ],
    (CLIENT, "check_signature"): [
        "try",
        "return authentic_signature(key, scheme, signature, hash)",
        "when panic(failure)",
        "abandon_connection(lease, WriteSide(sending = outgoing, during_handshake = TRUE))",
        "panic failure",
        "end try",
    ],
    (CLIENT, "finalize"): [
        "server_hash: Digest = sha_256(transcript)",
        "client_hash: Digest = server_hash",
        "certificate: @List(Byte) = NONE",
        "if client_certificate_requested",
        "certificate = empty_client_certificate()",
        "if not certificate?",
        "send_fatal_alert(lease, outgoing, INTERNAL_ERROR, deadline)",
        "return NONE",
        "end if",
        "client_hash = sha_256(transcript & certificate)",
        "end if",
        "mac: @Digest = finished_mac(secrets.traffic.client, client_hash)",
        "traffic: @TrafficSecrets = application_secrets(secrets.handshake, server_hash)",
        "if not mac? or not traffic?",
        "send_fatal_alert(lease, outgoing, INTERNAL_ERROR, deadline)",
        "return NONE",
        "end if",
        "message: @List(Byte) = handshake_message(FINISHED, mac.bytes)",
        "if not message?",
        "send_fatal_alert(lease, outgoing, INTERNAL_ERROR, deadline)",
        "return NONE",
        "end if",
        "received: @RecordProtector = new_protection(traffic.server, cipher)",
        "sent: @RecordProtector = new_protection(traffic.client, cipher)",
        "if not received? or not sent?",
        "send_fatal_alert(lease, outgoing, INTERNAL_ERROR, deadline)",
        "return NONE",
        "end if",
        "protection: RecordProtector = outgoing",
        "if certificate?",
        "after_certificate: @RecordProtector = send_tls_record(lease, protection, HandshakeRecord, certificate, deadline)",
        "if not after_certificate?",
        "return NONE",
        "end if",
        "protection = after_certificate",
        "end if",
        "advanced: @RecordProtector = send_tls_record(lease, protection, HandshakeRecord, message, deadline)",
        "if not advanced?",
        "return NONE",
        "end if",
        "return TlsSession(receiving = received, sending = sent, peer_updates = 0)",
    ],
    (KEYS, "extract"): [
        "return hmac_256(salt, input_key)",
    ],
    (KEYS, "zero_secret"): [
        "return repeat(List(ZERO_OCTET), SHA256_BYTES)",
    ],
    (KEYS, "derive_secret"): [
        "if count(hash.bytes) <> SHA256_BYTES",
        "return NONE",
        "end if",
        "output: @List(Byte) = expand_label(secret, label, hash.bytes, SHA256_BYTES)",
        "if output?",
        "return Digest(bytes = output)",
        "end if",
        "return NONE",
    ],
    (KEYS, "derive_traffic"): [
        "client: @Digest = derive_secret(secret, client_label, hash)",
        "server: @Digest = derive_secret(secret, server_label, hash)",
        "if client? and server?",
        "return TrafficSecrets(client = client, server = server)",
        "end if",
        "return NONE",
    ],
    (KEYS, "handshake_secrets"): [
        "if count(shared_key) == 0",
        "return NONE",
        "end if",
        "early: Digest = extract(zero_secret(), zero_secret())",
        'initial: @Digest = derive_secret(early, DERIVED_LABEL, sha_256(""))',
        "if not initial?",
        "return NONE",
        "end if",
        "handshake: Digest = extract(initial.bytes, shared_key)",
        "traffic: @TrafficSecrets = derive_traffic(handshake, CLIENT_HANDSHAKE_LABEL, SERVER_HANDSHAKE_LABEL, hello_hash)",
        "if traffic?",
        "return HandshakeSecrets(handshake = handshake, traffic = traffic)",
        "end if",
        "return NONE",
    ],
    (KEYS, "application_secrets"): [
        'derived: @Digest = derive_secret(handshake, DERIVED_LABEL, sha_256(""))',
        "if not derived?",
        "return NONE",
        "end if",
        "master: Digest = extract(derived.bytes, zero_secret())",
        "return derive_traffic(master, CLIENT_APPLICATION_LABEL, SERVER_APPLICATION_LABEL, server_finished_hash)",
    ],
    (KEYS, "finished_mac"): [
        "if count(transcript_hash.bytes) <> SHA256_BYTES",
        "return NONE",
        "end if",
        "empty: List(Byte) = List()",
        "key: @List(Byte) = expand_label(base_secret, FINISHED_LABEL, empty, SHA256_BYTES)",
        "if key?",
        "return hmac_256(key, transcript_hash.bytes)",
        "end if",
        "return NONE",
    ],
    (SOCKET, "alert_description"): [
        "case alert is",
        "when RecordUnexpectedMessage",
        "return UNEXPECTED_MESSAGE",
        "when RecordBadMac",
        "return BAD_RECORD_MAC",
        "when RecordOverflow",
        "return RECORD_OVERFLOW",
        "when RecordDecodeError",
        "return DECODE_ERROR",
        "when RecordIllegalParameter",
        "return ILLEGAL_PARAMETER",
        "end case",
    ],
}

# The value of each Lean constant: (file, Brava name, Lean name).
CONSTANTS = [
    (WIRE, "SERVER_HELLO: Byte", "SERVER_HELLO"),
    (WIRE, "ENCRYPTED_EXTENSIONS: Byte", "ENCRYPTED_EXTENSIONS"),
    (WIRE, "CERTIFICATE: Byte", "CERTIFICATE"),
    (WIRE, "CERTIFICATE_REQUEST: Byte", "CERTIFICATE_REQUEST"),
    (WIRE, "CERTIFICATE_VERIFY: Byte", "CERTIFICATE_VERIFY"),
    (WIRE, "FINISHED: Byte", "FINISHED"),
    (WIRE, "MESSAGE_HASH: Byte", "MESSAGE_HASH"),
    (CLIENT, "ALERT_DESCRIPTION_INDEX", "ALERT_DESCRIPTION_INDEX"),
    (CLIENT, "CLOSE_NOTIFY_ALERT: Byte", "CLOSE_NOTIFY_ALERT"),
    (CLIENT, "BAD_CERTIFICATE: Byte", "BAD_CERTIFICATE"),
    (CLIENT, "CERTIFICATE_UNKNOWN: Byte", "CERTIFICATE_UNKNOWN"),
    (CLIENT, "UNKNOWN_CA: Byte", "UNKNOWN_CA"),
    (CLIENT, "DECRYPT_ERROR: Byte", "DECRYPT_ERROR"),
    (CLIENT, "PROTOCOL_VERSION: Byte", "PROTOCOL_VERSION"),
    (CLIENT, "MISSING_EXTENSION: Byte", "MISSING_EXTENSION"),
    (CLIENT, "UNSUPPORTED_EXTENSION: Byte", "UNSUPPORTED_EXTENSION"),
    (CLIENT, "INTERNAL_ERROR: Byte", "INTERNAL_ERROR"),
    (SOCKET, "UNEXPECTED_MESSAGE: Byte", "UNEXPECTED_MESSAGE"),
    (SOCKET, "BAD_RECORD_MAC: Byte", "BAD_RECORD_MAC"),
    (SOCKET, "RECORD_OVERFLOW: Byte", "RECORD_OVERFLOW"),
    (SOCKET, "ILLEGAL_PARAMETER: Byte", "ILLEGAL_PARAMETER"),
    (SOCKET, "DECODE_ERROR: Byte", "DECODE_ERROR"),
    (KEYS, "SHA256_BYTES", "SHA256_BYTES"),
]

# The key-schedule labels: (Brava constant, Lean `Label` constructor).
LABELS = [
    ("DERIVED_LABEL", "derived"),
    ("CLIENT_HANDSHAKE_LABEL", "cHs"),
    ("SERVER_HANDSHAKE_LABEL", "sHs"),
    ("CLIENT_APPLICATION_LABEL", "cAp"),
    ("SERVER_APPLICATION_LABEL", "sAp"),
    ("FINISHED_LABEL", "finished"),
]

# Declarations checked as text (the model states them with the same constants).
TEXTS = [
    (WIRE, r"\n\s*MAX_HANDSHAKE_RECORDS = 4 \+ 64 \* 1024\n"),
    (CLIENT, r"\n\s*MAX_FLIGHT_RECORDS = MAX_HANDSHAKE_RECORDS \+ 2\n"),
    (KEYS, r"\n\s*ZERO_OCTET: Byte = 0\n"),
]


def generate(read):
    facts = []
    for path, brava, lean in CONSTANTS:
        m = re.search(r"\n\s*" + re.escape(brava) + r" = (0x[0-9A-Fa-f_]+|[0-9_]+)\n", read(path))
        require(m, f"{path}: constant {brava} not found")
        facts.append(f"theorem {lean}_src : {lean} = {int(m.group(1).replace('_', ''), 0)} := rfl")
    texts = []
    for brava, ctor in LABELS:
        m = re.search(r"\n\s*" + brava + r': String = "([^"]*)"\n', read(KEYS))
        require(m, f"label {brava} not found")
        texts.append(m.group(1))
        facts.append(f'theorem label_{ctor}_src : Label.text .{ctor} = "{m.group(1)}" := rfl')
    require(len(set(texts)) == len(texts), "two key-schedule labels are equal")
    for path, pattern in TEXTS:
        require(re.search(pattern, read(path)), f"{path}: {pattern} not found")
    facts.append("theorem MAX_HANDSHAKE_RECORDS_src : MAX_HANDSHAKE_RECORDS = 4 + 64 * 1024 := rfl")
    facts.append("theorem MAX_FLIGHT_RECORDS_src : MAX_FLIGHT_RECORDS = MAX_HANDSHAKE_RECORDS + 2 := rfl")
    facts.append("theorem zeroSecret_src : zeroSecret = List.replicate SHA256_BYTES 0 := rfl")

    for (path, name), want in PINNED.items():
        have = statements(body(read(path), name))
        require(have == want, f"{name}: statements differ from the pinned list:\n"
                + "\n".join(f"  {h!r}" for h in have))
    lines = "\n".join(facts)
    return f"""import NetCrypto.TlsHandshakeImpl
/-! Generated by tools/check_tls_handshake.py from net_tls_client.brava,
net_tls_keys.brava, net_tls_socket.brava and net_tls_handshake_wire.brava:
the constants and key-schedule labels of NetCrypto/TlsHandshakeImpl.lean are
the source's; every statement of the transcribed functions is pinned. -/
namespace NetCrypto.TlsHandshakeSource
open NetCrypto.TlsHandshake

{lines}

end NetCrypto.TlsHandshakeSource
"""


def main():
    root, proof = Path(sys.argv[1]), Path(sys.argv[2])

    def read(rel):
        return (root / rel).read_text(encoding="utf-8").replace("\r\n", "\n")

    text = generate(read)
    if "--compare" in sys.argv[3:]:
        have = proof.read_text(encoding="utf-8").replace("\r\n", "\n")
        require(have == text, f"{proof} differs from the text the sources generate")
        print(f"{proof} matches the sources")
        return
    proof.write_text(text, encoding="utf-8", newline="\n")
    print(f"wrote {proof}")


if __name__ == "__main__":
    main()
