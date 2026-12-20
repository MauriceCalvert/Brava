"""Check NetTlsServerHello's negotiation against NetCrypto/TlsServerHelloImpl.lean.

The checker reads standard_source/NetTlsServerHello/net_tls_server_hello.brava
and standard_source/NetTlsHandshakeWire/net_tls_handshake_wire.brava and
requires every statement of choose_suite, share_for, choose_share,
group_word, same_name, same_protocols, retried_share, choose_protocol,
scheme_for and choose_identity to be the pinned one (TlsServerHelloImpl
transcribes them; finding #2243). It reads the constants these use and
writes NetCrypto/TlsServerHelloSource.lean, which states that each is the
model's (`rfl`) and restates the TlsServerHelloProof characterisations for
the pinned model.

Usage (from lean/featherweight):
  python tools/check_tls_server_hello.py ../.. NetCrypto/TlsServerHelloSource.lean [--compare]
"""
import re
import sys
from pathlib import Path

from check_p256_core import body, require, statements
from check_rsa import check

HELLO = "standard_source/NetTlsServerHello/net_tls_server_hello.brava"
WIRE = "standard_source/NetTlsHandshakeWire/net_tls_handshake_wire.brava"

PINNED = {
    (HELLO, "choose_suite"): [
        'for suite in suites',
        'if suite == AES128_GCM_SUITE',
        'return Aes128Gcm',
        'end if',
        'if suite == CHACHA20_POLY1305_SUITE',
        'return Chacha20Poly1305',
        'end if',
        'end for',
        'return NONE',
    ],
    (HELLO, "share_for"): [
        'for share in shares',
        'if share.code == code',
        'return share.key',
        'end if',
        'end for',
        'return NONE',
    ],
    (HELLO, "choose_share"): [
        'x25519_key: @List(Byte) = share_for(offer.shares, X25519_CODE)',
        'if x25519_key?',
        'return UseShare(share = KeyShare(named = X25519, public_key = x25519_key))',
        'end if',
        'p256_key: @List(Byte) = share_for(offer.shares, P256_CODE)',
        'if p256_key?',
        'return UseShare(share = KeyShare(named = P256, public_key = p256_key))',
        'end if',
        'if contains(offer.groups, X25519_CODE)',
        'return RetryGroup(requested = X25519)',
        'end if',
        'if contains(offer.groups, P256_CODE)',
        'return RetryGroup(requested = P256)',
        'end if',
        'return NoCommonGroup',
    ],
    (HELLO, "group_word"): [
        'case named is',
        'when X25519',
        'return X25519_CODE',
        'when P256',
        'return P256_CODE',
        'end case',
    ],
    (HELLO, "same_name"): [
        'if first? and second?',
        'return first == second',
        'end if',
        'return not first? and not second?',
    ],
    (HELLO, "same_protocols"): [
        'if first? and second?',
        'return first == second',
        'end if',
        'return not first? and not second?',
    ],
    (HELLO, "retried_share"): [
        'if second.random <> first.random or second.session_id <> first.session_id or',
        'second.suites <> first.suites or second.groups <> first.groups or second.schemes <> first.schemes or',
        'not same_name(first.server_name, second.server_name) or',
        'not same_protocols(first.protocols, second.protocols) or count(second.shares) <> 1',
        'return NONE',
        'end if',
        'share: OfferedShare = second.shares[1]',
        'if share.code <> group_word(requested)',
        'return NONE',
        'end if',
        'return KeyShare(named = requested, public_key = share.key)',
    ],
    (HELLO, "choose_protocol"): [
        'if not offered? or count(server_protocols) == 0',
        'return NoProtocolOffered',
        'end if',
        'client_protocols: List(List(Byte)) = offered',
        'index: Count = 0',
        'for protocol in server_protocols',
        'index = index + 1',
        'if contains(client_protocols, protocol)',
        'return ProtocolAgreed(index = index)',
        'end if',
        'end for',
        'return NoCommonProtocol',
    ],
    (HELLO, "scheme_for"): [
        'case kind is',
        'when P256PrivateKey',
        'return ECDSA_P256_SHA256',
        'when Ed25519PrivateKey',
        'return ED25519_SCHEME',
        'end case',
    ],
    (HELLO, "choose_identity"): [
        'any_named: Boolean = contains(named, TRUE)',
        'index: Count = 0',
        'for kind in kinds',
        'index = index + 1',
        'candidate: Boolean = TRUE',
        'if any_named',
        'flag: @Boolean = get(named, index)',
        'candidate = flag? and flag',
        'end if',
        'if candidate and contains(schemes, scheme_for(kind))',
        'return index',
        'end if',
        'end for',
        'return NONE',
    ],
}

NUMBER = r"(0x[0-9A-Fa-f_]+|[0-9_]+)"
# (file, Lean constant, pattern whose group 1 is the source's number)
CONSTANTS = [
    (HELLO, "AES128_GCM_SUITE", r"\n\s*AES128_GCM_SUITE: WireWord = " + NUMBER + r"\n"),
    (HELLO, "CHACHA20_POLY1305_SUITE", r"\n\s*CHACHA20_POLY1305_SUITE: WireWord = " + NUMBER + r"\n"),
    (HELLO, "X25519_CODE", r"\n\s*X25519_CODE: WireWord = " + NUMBER + r"\n"),
    (HELLO, "P256_CODE", r"\n\s*P256_CODE: WireWord = " + NUMBER + r"\n"),
    (WIRE, "ECDSA_P256_SHA256", r"\n\s*ECDSA_P256_SHA256: WireWord = " + NUMBER + r"\n"),
    (WIRE, "ED25519_SCHEME", r"\n\s*ED25519_SCHEME: WireWord = " + NUMBER + r"\n"),
]


def number(text):
    return int(text.replace("_", ""), 0)


def generate(texts):
    got = {}
    for (path, name), want in PINNED.items():
        have = statements(body(texts[path], name))
        check(have, want, name)
        got[name] = have
    facts = []
    for path, const, pattern in CONSTANTS:
        m = re.search(pattern, texts[path])
        require(m, f"{const}: {pattern} not found in {path}")
        facts.append(f"theorem {const}_src : {const} = {number(m.group(1))} := rfl")
    listing = "\n".join(f"{name}:\n" + "\n".join(f"  {s}" for s in stmts) for name, stmts in got.items())
    constants = "\n".join(facts)
    return f"""import NetCrypto.TlsServerHelloProof
/-! Generated by tools/check_tls_server_hello.py from net_tls_server_hello.brava
and net_tls_handshake_wire.brava. The statements below are pinned;
NetCrypto/TlsServerHelloImpl.lean transcribes them.

{listing}
-/
namespace NetCrypto.TlsServerHelloSource
open NetCrypto.TlsServerHelloImpl NetCrypto.TlsServerHelloProof

-- the constants, as the sources state them
{constants}

-- the suite: the first in the client's order that the server supports
theorem choose_suite_src (suites : List Nat) (c : RecordCipher) :
    chooseSuite suites = some c ↔
      ∃ pre rest, suites = pre ++ suiteWord c :: rest ∧ ∀ w ∈ pre, ¬ Supported w :=
  chooseSuite_some_iff suites c

theorem choose_suite_none_src (suites : List Nat) :
    chooseSuite suites = none ↔ ∀ w ∈ suites, ¬ Supported w := chooseSuite_none_iff suites

-- the group: an x25519 share, a secp256r1 share, a retry for x25519, for secp256r1, none
theorem choose_share_x25519_src (o : ClientHelloOffer) (k : Bytes) :
    chooseShare o = .useShare ⟨.x25519, k⟩ ↔ FirstShare o.shares X25519_CODE k := chooseShare_x25519_iff o k

theorem choose_share_p256_src (o : ClientHelloOffer) (k : Bytes) :
    chooseShare o = .useShare ⟨.p256, k⟩ ↔ NoShare o.shares X25519_CODE ∧ FirstShare o.shares P256_CODE k :=
  chooseShare_p256_iff o k

theorem choose_share_retry_x25519_src (o : ClientHelloOffer) :
    chooseShare o = .retryGroup .x25519 ↔
      NoShare o.shares X25519_CODE ∧ NoShare o.shares P256_CODE ∧ X25519_CODE ∈ o.groups :=
  chooseShare_retry_x25519_iff o

theorem choose_share_retry_p256_src (o : ClientHelloOffer) :
    chooseShare o = .retryGroup .p256 ↔
      NoShare o.shares X25519_CODE ∧ NoShare o.shares P256_CODE ∧ X25519_CODE ∉ o.groups ∧ P256_CODE ∈ o.groups :=
  chooseShare_retry_p256_iff o

theorem choose_share_none_src (o : ClientHelloOffer) :
    chooseShare o = .noCommonGroup ↔
      NoShare o.shares X25519_CODE ∧ NoShare o.shares P256_CODE ∧ X25519_CODE ∉ o.groups ∧ P256_CODE ∉ o.groups :=
  chooseShare_none_iff o

-- the second ClientHello: the first with one share of the requested group
theorem retried_share_src (first second : ClientHelloOffer) (requested : KeyGroup) (share : KeyShare) :
    retriedShare first second requested = some share ↔
      share.named = requested ∧ second = {{ first with shares := [⟨groupWord requested, share.publicKey⟩] }} :=
  retriedShare_some_iff first second requested share

-- ALPN: none, the first server protocol the client offers, no_application_protocol
theorem choose_protocol_offered_src (server : List Bytes) (offered : Option (List Bytes)) :
    chooseProtocol server offered = .noProtocolOffered ↔ offered = none ∨ server = [] :=
  chooseProtocol_offered_iff server offered

theorem choose_protocol_agreed_src (server : List Bytes) (offered : Option (List Bytes)) (i : Nat) :
    chooseProtocol server offered = .protocolAgreed i ↔
      ∃ client pre p rest, offered = some client ∧ server = pre ++ p :: rest ∧ i = pre.length + 1 ∧
        p ∈ client ∧ ∀ q ∈ pre, q ∉ client :=
  chooseProtocol_agreed_iff server offered i

theorem choose_protocol_none_src (server : List Bytes) (offered : Option (List Bytes)) :
    chooseProtocol server offered = .noCommonProtocol ↔
      ∃ client, offered = some client ∧ server ≠ [] ∧ ∀ q ∈ server, q ∉ client :=
  chooseProtocol_none_iff server offered

-- the identity: the first that fits; none (handshake_failure) when none fits
theorem choose_identity_src (kinds : List PrivateKeyKind) (named : List Bool) (schemes : List Nat) (i : Nat) :
    chooseIdentity kinds named schemes = some i ↔
      ∃ pre kind rest, kinds = pre ++ kind :: rest ∧ i = pre.length + 1 ∧ Fits named schemes i kind ∧
        ∀ j (hj : j < pre.length), ¬ Fits named schemes (j + 1) pre[j] :=
  chooseIdentity_some_iff kinds named schemes i

theorem choose_identity_none_src (kinds : List PrivateKeyKind) (named : List Bool) (schemes : List Nat) :
    chooseIdentity kinds named schemes = none ↔ ∀ j (hj : j < kinds.length), ¬ Fits named schemes (j + 1) kinds[j] :=
  chooseIdentity_none_iff kinds named schemes

end NetCrypto.TlsServerHelloSource
"""


def main():
    root, proof = Path(sys.argv[1]), Path(sys.argv[2])
    texts = {p: (root / p).read_text(encoding="utf-8").replace("\r\n", "\n") for p in (HELLO, WIRE)}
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
