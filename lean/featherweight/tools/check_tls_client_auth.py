"""Check NetTlsClientAuth against NetCrypto/TlsClientAuthImpl.lean.

The checker reads standard_source/NetTlsClientAuth/net_tls_client_auth.brava,
standard_source/NetTlsHandshakeWire/net_tls_handshake_wire.brava and
standard_source/NetTlsServerHello/net_tls_server_hello.brava and requires
every statement of certificate_request, requested_scheme,
requested_schemes, scheme_list, client_scheme, client_verify_content,
client_certificate_chain, encode_wire_word, read_wire_word,
handshake_message, empty_client_certificate and server_verify_content to be
the pinned one (TlsClientAuthImpl transcribes them; finding #2244). It reads
the constants these use and writes NetCrypto/TlsClientAuthSource.lean,
which states that each is the model's (`rfl`) and restates the
TlsClientAuthProof characterisations for the pinned model.

Usage (from lean/featherweight):
  python tools/check_tls_client_auth.py ../.. NetCrypto/TlsClientAuthSource.lean [--compare]
"""
import re
import sys
from pathlib import Path

from check_p256_core import body, require, statements
from check_rsa import check

AUTH = "standard_source/NetTlsClientAuth/net_tls_client_auth.brava"
WIRE = "standard_source/NetTlsHandshakeWire/net_tls_handshake_wire.brava"
HELLO = "standard_source/NetTlsServerHello/net_tls_server_hello.brava"

PINNED = {
    (AUTH, "certificate_request"): [
        'schemes: List(Byte) = encode_wire_word(ECDSA_P256_SHA256) & encode_wire_word(ED25519_SCHEME)',
        'listed: List(Byte) = encode_wire_word(SCHEME_LIST_BYTES) & schemes',
        'extension: List(Byte) = encode_wire_word(SIGNATURE_ALGORITHMS_EXTENSION) &',
        'encode_wire_word(SCHEME_EXTENSION_BYTES) & listed',
        'body: List(Byte) = List(EMPTY_CONTEXT) & encode_wire_word(REQUEST_EXTENSIONS_BYTES) & extension',
        'return handshake_message(CERTIFICATE_REQUEST, body)',
    ],
    (AUTH, "requested_scheme"): [
        'return scheme == ECDSA_P256_SHA256 or scheme == ED25519_SCHEME',
    ],
    (AUTH, "requested_schemes"): [
        'if count(body) < REQUEST_CONTEXT_PREFIX',
        'return NONE',
        'end if',
        'extensions: @List(TlsExtension) = parse_extensions(right(body, count(body) - REQUEST_CONTEXT_PREFIX))',
        'if not extensions?',
        'return NONE',
        'end if',
        'for item in extensions',
        'if item.kind == SIGNATURE_ALGORITHMS_EXTENSION',
        'return scheme_list(item.value)',
        'end if',
        'end for',
        'return NONE',
    ],
    (AUTH, "scheme_list"): [
        'size: @WireWord = read_wire_word(value, 1)',
        'if not size? or size == 0 or Math.remainder(size, WIRE_WORD_BYTES) <> 0 or',
        'count(value) <> size + WIRE_WORD_BYTES',
        'return NONE',
        'end if',
        'schemes: List(WireWord) = List()',
        'rest: List(Byte) = right(value, count(value) - WIRE_WORD_BYTES)',
        'while count(rest) >= WIRE_WORD_BYTES',
        'scheme: @WireWord = read_wire_word(rest, 1)',
        'if not scheme?',
        'return NONE',
        'end if',
        'schemes = append(schemes, scheme)',
        'rest = right(rest, count(rest) - WIRE_WORD_BYTES)',
        'end while',
        'return schemes',
    ],
    (AUTH, "client_scheme"): [
        'wanted: WireWord = scheme_for(kind)',
        'if contains(schemes, wanted)',
        'return wanted',
        'end if',
        'return NONE',
    ],
    (AUTH, "client_verify_content"): [
        'padding: List(Byte) = repeat(List(VERIFY_PADDING), VERIFY_PADDING_LENGTH)',
        'return padding & Utf8.encode(CLIENT_VERIFY_CONTEXT) & List(VERIFY_SEPARATOR) & transcript_hash',
    ],
    (AUTH, "client_certificate_chain"): [
        'if body == EMPTY_CERTIFICATE_BODY',
        'return NoClientCertificate',
        'end if',
        'decoded: Result(List(List(Byte)), ChainFailure) = decode_certificate_chain(body)',
        'case decoded is',
        'when Ok',
        'return ClientChainOf(chain = decoded.value)',
        'when Err',
        'return ClientChainFailed(failure = decoded.error)',
        'end case',
    ],
    (WIRE, "encode_wire_word"): [
        'return List(Byte(Math.quotient(value, OCTET_RADIX)), Byte(Math.remainder(value, OCTET_RADIX)))',
    ],
    (WIRE, "read_wire_word"): [
        'high: @Byte = octet_at(bytes, offset)',
        'low: @Byte = octet_at(bytes, offset + 1)',
        'if not high? or not low?',
        'return NONE',
        'end if',
        'return WireWord(high * OCTET_RADIX + low)',
    ],
    (WIRE, "handshake_message"): [
        "size: @WireHandshakeLength = WireHandshakeLength'try(count(payload))",
        'if not size?',
        'return NONE',
        'end if',
        'high: Byte = Byte(Math.quotient(size, DOUBLE_OCTET_RADIX))',
        'lower: WireWord = WireWord(Math.remainder(size, DOUBLE_OCTET_RADIX))',
        'return List(kind, high) & encode_wire_word(lower) & payload',
    ],
    (WIRE, "empty_client_certificate"): [
        'zero: List(Byte) = List(Byte(0))',
        'return handshake_message(CERTIFICATE, repeat(zero, CERTIFICATE_LIST_PREFIX))',
    ],
    (HELLO, "server_verify_content"): [
        'padding: List(Byte) = repeat(List(VERIFY_PADDING), VERIFY_PADDING_LENGTH)',
        'return padding & Utf8.encode(SERVER_VERIFY_CONTEXT) & List(VERIFY_SEPARATOR) & transcript_hash',
    ],
}

NUMBER = r"(0x[0-9A-Fa-f_]+|[0-9_]+)"
# (file, theorem, Lean constant, pattern, kind): kind "number" reads group 1
# as a number, "list" as a list of numbers, "string" as a string literal;
# "text" only requires the pattern (the line the model states as is).
CONSTANTS = [
    (AUTH, "EMPTY_CONTEXT_src", "EMPTY_CONTEXT", r"\n\s*EMPTY_CONTEXT: Byte = " + NUMBER + r"\n", "number"),
    (AUTH, "REQUEST_CONTEXT_PREFIX_src", "REQUEST_CONTEXT_PREFIX",
     r"\n\s*REQUEST_CONTEXT_PREFIX = " + NUMBER + r"\n", "number"),
    (AUTH, "SCHEME_LIST_BYTES_src", "SCHEME_LIST_BYTES",
     r"\n\s*SCHEME_LIST_BYTES: WireWord = " + NUMBER + r"\n", "number"),
    (AUTH, "SCHEME_EXTENSION_BYTES_src", "SCHEME_EXTENSION_BYTES",
     r"\n\s*SCHEME_EXTENSION_BYTES: WireWord = " + NUMBER + r"\n", "number"),
    (AUTH, "REQUEST_EXTENSIONS_BYTES_src", "REQUEST_EXTENSIONS_BYTES",
     r"\n\s*REQUEST_EXTENSIONS_BYTES: WireWord = " + NUMBER + r"\n", "number"),
    (AUTH, "EMPTY_CERTIFICATE_BODY_src", "EMPTY_CERTIFICATE_BODY",
     r"\n\s*EMPTY_CERTIFICATE_BODY: List\(Byte\) = List\(([0-9, ]+)\)\n", "list"),
    (AUTH, "VERIFY_PADDING_src", "VERIFY_PADDING", r"\n\s*VERIFY_PADDING: Byte = " + NUMBER + r"\n", "number"),
    (AUTH, "VERIFY_PADDING_LENGTH_src", "VERIFY_PADDING_LENGTH",
     r"\n\s*VERIFY_PADDING_LENGTH = " + NUMBER + r"\n", "number"),
    (AUTH, "VERIFY_SEPARATOR_src", "VERIFY_SEPARATOR", r"\n\s*VERIFY_SEPARATOR: Byte = " + NUMBER + r"\n", "number"),
    (AUTH, "CLIENT_VERIFY_CONTEXT_src", "CLIENT_VERIFY_CONTEXT",
     r'\n\s*CLIENT_VERIFY_CONTEXT: String = "([^"]*)"\n', "string"),
    (HELLO, "SERVER_VERIFY_PADDING_src", "VERIFY_PADDING", r"\n\s*VERIFY_PADDING: Byte = " + NUMBER + r"\n", "number"),
    (HELLO, "SERVER_VERIFY_PADDING_LENGTH_src", "VERIFY_PADDING_LENGTH",
     r"\n\s*VERIFY_PADDING_LENGTH = " + NUMBER + r"\n", "number"),
    (HELLO, "SERVER_VERIFY_SEPARATOR_src", "VERIFY_SEPARATOR",
     r"\n\s*VERIFY_SEPARATOR: Byte = " + NUMBER + r"\n", "number"),
    (HELLO, "SERVER_VERIFY_CONTEXT_src", "SERVER_VERIFY_CONTEXT",
     r'\n\s*SERVER_VERIFY_CONTEXT: String = "([^"]*)"\n', "string"),
    (WIRE, "CERTIFICATE_src", "CERTIFICATE", r"\n\s*CERTIFICATE: Byte = " + NUMBER + r"\n", "number"),
    (WIRE, "CERTIFICATE_REQUEST_src", "CERTIFICATE_REQUEST",
     r"\n\s*CERTIFICATE_REQUEST: Byte = " + NUMBER + r"\n", "number"),
    (WIRE, "SIGNATURE_ALGORITHMS_EXTENSION_src", "SIGNATURE_ALGORITHMS_EXTENSION",
     r"\n\s*SIGNATURE_ALGORITHMS_EXTENSION: WireWord = " + NUMBER + r"\n", "number"),
    (WIRE, "WIRE_WORD_BYTES_src", "WIRE_WORD_BYTES", r"\n\s*WIRE_WORD_BYTES = " + NUMBER + r"\n", "number"),
    (WIRE, "OCTET_RADIX_src", "OCTET_RADIX", r"\n\s*OCTET_RADIX = " + NUMBER + r"\n", "number"),
    (WIRE, None, None, r"\n\s*DOUBLE_OCTET_RADIX = OCTET_RADIX \* OCTET_RADIX\n", "text"),
    (WIRE, None, None, r"\n\s*type WireHandshakeLength is 0\.\.DOUBLE_OCTET_RADIX \* OCTET_RADIX - 1\n", "text"),
    (WIRE, "CERTIFICATE_LIST_PREFIX_src", "CERTIFICATE_LIST_PREFIX",
     r"\n\s*CERTIFICATE_LIST_PREFIX = " + NUMBER + r"\n", "number"),
    (WIRE, "ECDSA_P256_SHA256_src", "ECDSA_P256_SHA256",
     r"\n\s*ECDSA_P256_SHA256: WireWord = " + NUMBER + r"\n", "number"),
    (WIRE, "ED25519_SCHEME_src", "ED25519_SCHEME", r"\n\s*ED25519_SCHEME: WireWord = " + NUMBER + r"\n", "number"),
]


def number(text):
    return int(text.replace("_", ""), 0)


def fact(name, const, kind, value):
    if kind == "number":
        return f"theorem {name} : {const} = {number(value)} := rfl"
    if kind == "list":
        items = ", ".join(str(number(v.strip())) for v in value.split(","))
        return f"theorem {name} : {const} = [{items}] := rfl"
    return f'theorem {name} : {const} = "{value}" := rfl'


def generate(texts):
    got = {}
    for (path, name), want in PINNED.items():
        have = statements(body(texts[path], name))
        check(have, want, name)
        got[name] = have
    facts = []
    for path, name, const, pattern, kind in CONSTANTS:
        m = re.search(pattern, texts[path])
        require(m, f"{pattern} not found in {path}")
        if kind != "text":
            facts.append(fact(name, const, kind, m.group(1)))
    listing = "\n".join(f"{name}:\n" + "\n".join(f"  {s}" for s in stmts) for name, stmts in got.items())
    constants = "\n".join(facts)
    return f"""import NetCrypto.TlsClientAuthProof
/-! Generated by tools/check_tls_client_auth.py from net_tls_client_auth.brava,
net_tls_handshake_wire.brava and net_tls_server_hello.brava. The statements
below are pinned; NetCrypto/TlsClientAuthImpl.lean transcribes them.

{listing}
-/
namespace NetCrypto.TlsClientAuthSource
open NetCrypto.TlsServerHelloImpl NetCrypto.TlsClientAuthImpl NetCrypto.TlsClientAuthProof

-- the constants, as the sources state them
{constants}

-- the CertificateRequest: an empty context, signature_algorithms with P-256 then Ed25519
theorem certificate_request_src :
    certificateRequest = some [13, 0, 0, 13, 0, 0, 10, 0, 13, 0, 6, 0, 4, 0x04, 0x03, 0x08, 0x07] :=
  certificateRequest_eq

-- a client CertificateVerify scheme is accepted exactly when the request lists it
theorem requested_scheme_src (s : Nat) :
    requestedScheme s = true ↔ ∃ l, schemeList (encodeSchemes [ECDSA_P256_SHA256, ED25519_SCHEME]) = some l ∧ s ∈ l :=
  requestedScheme_listed s

-- signature_algorithms: read exactly from the encoding of a non-empty scheme list
theorem scheme_list_encode_src (l : List Nat) (hne : l ≠ []) (hw : ∀ w ∈ l, w < 65536) :
    schemeList (encodeSchemes l) = some l := schemeList_encode l hne hw

theorem scheme_list_some_src (v : Bytes) (l : List Nat) (hb : ∀ x ∈ v, x < 256) (hs : schemeList v = some l) :
    l ≠ [] ∧ v = encodeSchemes l := schemeList_some v l hb hs

-- the client reads the schemes of the first signature_algorithms extension
theorem requested_schemes_src (parse : Bytes → Option (List TlsExtension)) (body : Bytes) (l : List Nat) :
    requestedSchemes parse body = some l ↔
      ∃ context rest exts pre e post, body = context :: rest ∧ parse rest = some exts ∧
        exts = pre ++ e :: post ∧ (∀ x ∈ pre, x.kind ≠ SIGNATURE_ALGORITHMS_EXTENSION) ∧
        e.kind = SIGNATURE_ALGORITHMS_EXTENSION ∧ schemeList e.value = some l :=
  requestedSchemes_some_iff parse body l

-- the client signs with its key's scheme, when the request lists it
theorem client_scheme_src (kind : PrivateKeyKind) (schemes : List Nat) (w : Nat) :
    clientScheme kind schemes = some w ↔ w = schemeFor kind ∧ schemeFor kind ∈ schemes :=
  clientScheme_some_iff kind schemes w

theorem client_scheme_none_src (kind : PrivateKeyKind) (schemes : List Nat) :
    clientScheme kind schemes = none ↔ schemeFor kind ∉ schemes := clientScheme_none_iff kind schemes

-- the signed content: RFC 8446 4.4.3, never a server's
theorem client_verify_content_src (hash : Bytes) :
    clientVerifyContent hash =
      List.replicate 64 0x20 ++ asciiOctets "TLS 1.3, client CertificateVerify" ++ [0] ++ hash :=
  clientVerifyContent_eq hash

theorem client_verify_content_ne_server_src (hash hash' : Bytes) :
    clientVerifyContent hash ≠ serverVerifyContent hash' := clientVerifyContent_ne_server hash hash'

-- the server reads no certificate exactly from the client's empty Certificate
theorem client_certificate_chain_none_src (decode : Bytes → Except ChainFailure (List Bytes)) (body : Bytes) :
    clientCertificateChain decode body = .noClientCertificate ↔ body = EMPTY_CERTIFICATE_BODY :=
  clientCertificateChain_none_iff decode body

theorem client_certificate_chain_src (decode : Bytes → Except ChainFailure (List Bytes)) (body : Bytes)
    (chain : List Bytes) :
    clientCertificateChain decode body = .clientChainOf chain ↔
      body ≠ EMPTY_CERTIFICATE_BODY ∧ decode body = .ok chain :=
  clientCertificateChain_chain_iff decode body chain

theorem client_certificate_chain_failed_src (decode : Bytes → Except ChainFailure (List Bytes)) (body : Bytes)
    (failure : ChainFailure) :
    clientCertificateChain decode body = .clientChainFailed failure ↔
      body ≠ EMPTY_CERTIFICATE_BODY ∧ decode body = .error failure :=
  clientCertificateChain_failed_iff decode body failure

theorem empty_client_certificate_src (decode : Bytes → Except ChainFailure (List Bytes)) :
    ∃ message, emptyClientCertificate = some message ∧
      clientCertificateChain decode (message.drop 4) = .noClientCertificate :=
  emptyClientCertificate_read decode

end NetCrypto.TlsClientAuthSource
"""


def main():
    root, proof = Path(sys.argv[1]), Path(sys.argv[2])
    texts = {p: (root / p).read_text(encoding="utf-8").replace("\r\n", "\n") for p in (AUTH, WIRE, HELLO)}
    text = generate(texts)
    if "--compare" in sys.argv[3:]:
        have = proof.read_text(encoding="utf-8").replace("\r\n", "\n")
        require(have == text, f"{proof} differs from the text the sources generate")
        print(f"{proof} matches the sources")
        return
    proof.write_text(text, encoding="utf-8", newline="\n")
    print(f"wrote {proof}")


if __name__ == "__main__":
    main()
