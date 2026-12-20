"""Model mutants of NetCrypto/TlsClientAuthImpl.lean (finding #2244).

Each mutant changes one definition of the client authentication model; the
proofs (TlsClientAuthProof's characterisations) must then fail. The model
and the proof file are joined into one copy under SCRATCH (never the live
tree) and checked with `lake env lean`; one `lean` process at a time.

Usage (from lean/featherweight): python tools/tls_client_auth_model_mutants.py SCRATCH [ID,ID,...]
Exit 0 only when every mutant is rejected and the unmutated copy checks.
"""
import subprocess
import sys
from pathlib import Path

PARTS = ["NetCrypto/TlsServerHelloImpl.lean", "NetCrypto/TlsClientAuthImpl.lean", "NetCrypto/TlsClientAuthProof.lean"]
# The mutated part: TlsClientAuthImpl.
TARGET = 1
HEADER = ""

MUTANTS = [
    ("CM1", "def requestedScheme (scheme : Nat) : Bool := scheme == ECDSA_P256_SHA256 || scheme == ED25519_SCHEME",
     "def requestedScheme (scheme : Nat) : Bool := scheme == ECDSA_P256_SHA256 || scheme == ED25519_SCHEME + 1",
     "ed448 accepted for ed25519"),
    ("CM2", "      | some more => some (scheme :: more)", "      | some more => some (more ++ [scheme])",
     "schemes read in reverse order"),
    ("CM3", "    if size = 0 ∨ size % WIRE_WORD_BYTES ≠ 0", "    if size % WIRE_WORD_BYTES ≠ 0",
     "empty scheme list read"),
    ("CM4", "then schemeList item.value else firstSchemes rest", "then schemeList item.value else none",
     "only the first extension looked at"),
    ("CM5", "    match parseExtensions (body.drop REQUEST_CONTEXT_PREFIX) with", "    match parseExtensions body with",
     "context octet read as part of the extensions"),
    ("CM6", "  if wanted ∈ schemes then some wanted else none", "  some wanted",
     "client signs whatever the request lists"),
    ("CM7", "  padding ++ asciiOctets CLIENT_VERIFY_CONTEXT ++", "  padding ++ asciiOctets SERVER_VERIFY_CONTEXT ++",
     "client content under the server context"),
    ("CM8", "  if body = EMPTY_CERTIFICATE_BODY then .noClientCertificate", "  if body.length ≤ 4 then .noClientCertificate",
     "any short body read as no certificate"),
    ("CM9", "  let schemes := encodeWireWord ECDSA_P256_SHA256 ++ encodeWireWord ED25519_SCHEME",
     "  let schemes := encodeWireWord ED25519_SCHEME ++ encodeWireWord ECDSA_P256_SHA256",
     "request lists the schemes in the other order"),
    ("CM10", "def encodeWireWord (value : Nat) : Bytes := [value / OCTET_RADIX, value % OCTET_RADIX]",
     "def encodeWireWord (value : Nat) : Bytes := [value % OCTET_RADIX, value / OCTET_RADIX]",
     "wire words written little-endian"),
    ("CM11", "  handshakeMessage CERTIFICATE (List.replicate CERTIFICATE_LIST_PREFIX 0)",
     "  handshakeMessage CERTIFICATE (List.replicate 3 0)", "empty Certificate one octet short"),
    ("CM12", "  | some high, some low => some (high * OCTET_RADIX + low)", "  | some high, some low => some (low * OCTET_RADIX + high)",
     "wire words read little-endian"),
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
    base = scratch / "TlsClientAuth_base.lean"
    base.write_text(joined(texts), encoding="utf-8", newline="\n")
    base_ok = not check(here, base)
    base.unlink()
    print("unmutated", "checks" if base_ok else "FAILS", flush=True)
    results = []
    for ident, old, new, what in MUTANTS:
        if only and ident not in only:
            continue
        if texts[TARGET].count(old) != 1:
            results.append((ident, "no-match", what))
            continue
        copy = scratch / f"TlsClientAuth_{ident}.lean"
        copy.write_text(joined(texts[:TARGET] + [texts[TARGET].replace(old, new)] + texts[TARGET + 1:]), encoding="utf-8", newline="\n")
        results.append((ident, "lean-rejected" if check(here, copy) else "survived", what))
        print(ident, results[-1][1], flush=True)
        copy.unlink()
    for r in results:
        print(" | ".join(r))
    sys.exit(0 if base_ok and all(r[1] == "lean-rejected" for r in results) else 1)


if __name__ == "__main__":
    main()
