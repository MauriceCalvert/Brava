"""Model mutants of NetCrypto/TlsServerHelloImpl.lean (finding #2243).

Each mutant changes one definition of the server negotiation model; the
proofs (TlsServerHelloProof's characterisations) must then fail. The model
and the proof file are joined into one copy under SCRATCH (never the live
tree) and checked with `lake env lean`; one `lean` process at a time.

Usage (from lean/featherweight): python tools/tls_server_hello_model_mutants.py SCRATCH [ID,ID,...]
Exit 0 only when every mutant is rejected and the unmutated copy checks.
"""
import subprocess
import sys
from pathlib import Path

PARTS = ["NetCrypto/TlsServerHelloImpl.lean", "NetCrypto/TlsServerHelloProof.lean"]
HEADER = ""

MUTANTS = [
    ("SM1", "    if suite = AES128_GCM_SUITE then some .aes128Gcm",
     "    if suite = AES128_GCM_SUITE then some .chacha20Poly1305", "AES-128-GCM code chooses ChaCha20"),
    ("SM2", "  | some x25519Key => .useShare ⟨.x25519, x25519Key⟩",
     "  | some x25519Key => .useShare ⟨.p256, x25519Key⟩", "x25519 share agreed as P-256"),
    ("SM3", "      if X25519_CODE ∈ offer.groups then .retryGroup .x25519",
     "      if X25519_CODE ∈ offer.groups then .retryGroup .p256", "retry asks for the other group"),
    ("SM4", "second.sessionId ≠ first.sessionId ∨ second.suites ≠ first.suites ∨",
     "second.sessionId ≠ first.sessionId ∨", "second ClientHello may change the suites"),
    ("SM5", "    | [share] => if share.code ≠ groupWord requested then none else some ⟨requested, share.key⟩",
     "    | [share] => if false then none else some ⟨requested, share.key⟩", "share of any group after a retry"),
    ("SM6", "    if protocol ∈ client then .protocolAgreed (index + 1) else protocolLoop client (index + 1) rest",
     "    if protocol ∈ client then .protocolAgreed index else protocolLoop client (index + 1) rest",
     "ALPN index off by one"),
    ("SM7", "  | some client => if server.length = 0 then .noProtocolOffered else protocolLoop client 0 server",
     "  | some client => if server.length = 0 then .noCommonProtocol else protocolLoop client 0 server",
     "empty server list answers no_application_protocol"),
    ("SM8", "      | none => false) else true\n", "      | none => true) else true\n",
     "identity past the named list is a candidate"),
    ("SM9", "    if candidate = true ∧ schemeFor kind ∈ schemes then some (index + 1)",
     "    if candidate = true then some (index + 1)", "identity whose scheme the client does not list"),
    ("SM10", "  identityLoop named (decide (true ∈ named)) schemes 0 kinds",
     "  identityLoop named (decide (false ∈ named)) schemes 0 kinds", "SNI preference read from the wrong flag"),
    ("SM11", "  | share :: rest, code => if share.code = code then some share.key else shareFor rest code",
     "  | share :: rest, code => match shareFor rest code with\n    | some k => some k\n    | none => if share.code = code then some share.key else none",
     "the last share of a group, not the first"),
    ("SM12", "  | _, _ => first.isNone && second.isNone\n\ndef sameProtocols",
     "  | _, _ => true\n\ndef sameProtocols", "a second ClientHello may add or drop server_name"),
]


def joined(texts):
    body = []
    for text in texts:
        body.append("\n".join(line for line in text.split("\n") if not line.startswith("import ")))
    return HEADER + "\n".join(body)


def check(here, copy):
    run = subprocess.run(["lake", "env", "lean", str(copy)], cwd=here, capture_output=True, text=True,
                         encoding="utf-8", errors="replace")
    return run.returncode != 0 or "error" in run.stdout


def main():
    here = Path(__file__).resolve().parent.parent
    scratch = Path(sys.argv[1]).resolve()
    only = set(sys.argv[2].split(",")) if len(sys.argv) > 2 else None
    texts = [(here / p).read_text(encoding="utf-8").replace("\r\n", "\n") for p in PARTS]
    scratch.mkdir(parents=True, exist_ok=True)
    base = scratch / "TlsServerHello_base.lean"
    base.write_text(joined(texts), encoding="utf-8", newline="\n")
    base_ok = not check(here, base)
    base.unlink()
    print("unmutated", "checks" if base_ok else "FAILS", flush=True)
    results = []
    for ident, old, new, what in MUTANTS:
        if only and ident not in only:
            continue
        if texts[0].count(old) != 1:
            results.append((ident, "no-match", what))
            continue
        copy = scratch / f"TlsServerHello_{ident}.lean"
        copy.write_text(joined([texts[0].replace(old, new)] + texts[1:]), encoding="utf-8", newline="\n")
        results.append((ident, "lean-rejected" if check(here, copy) else "survived", what))
        print(ident, results[-1][1], flush=True)
        copy.unlink()
    for r in results:
        print(" | ".join(r))
    sys.exit(0 if base_ok and all(r[1] == "lean-rejected" for r in results) else 1)


if __name__ == "__main__":
    main()
