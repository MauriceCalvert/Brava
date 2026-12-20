"""Model mutants of NetCrypto/Pkcs8Impl.lean (finding #2242).

Each mutant changes one definition of the PKCS#8 reader model; the proofs
(Pkcs8Proof's completeness, Pkcs8Sound's soundness, so `readPkcs8_ok_iff`)
must then fail. The model, the profile and both proof files are joined into
one copy under SCRATCH (never the live tree) and checked with
`lake env lean`; one `lean` process at a time.

Usage (from lean/featherweight): python tools/pkcs8_model_mutants.py SCRATCH [ID,ID,...]
Exit 0 only when every mutant is rejected and the unmutated copy checks.
"""
import subprocess
import sys
from pathlib import Path

PARTS = ["NetCrypto/Pkcs8Impl.lean", "NetCrypto/Pkcs8Spec.lean", "NetCrypto/Pkcs8Proof.lean",
         "NetCrypto/Pkcs8Sound.lean"]
HEADER = "import NetCrypto.DerProof\nimport NetCrypto.DerSpec\n"

MUTANTS = [
    ("KM1", "      if v ≠ EC_KEY_VERSION ∨ s.length ≠ PRIVATE_KEY_OCTETS then .error .malformed",
     "      if v ≠ EC_KEY_VERSION then .error .malformed", "P-256 scalar of any length"),
    ("KM2", "      | some seed => if seed.length ≠ PRIVATE_KEY_OCTETS then .error .malformed else .ok ⟨.ed25519, seed, none⟩",
     "      | some seed => .ok ⟨.ed25519, seed, none⟩", "Ed25519 seed of any length"),
    ("KM3", "              if v ≠ VERSION_ZERO then .error .malformed",
     "              if v = [5] then .error .malformed", "any PKCS#8 version"),
    ("KM4", "                  | some head => if head ≠ UNCOMPRESSED then .error .malformed else .ok (part.tag + 1, some bits.octets)",
     "                  | some head => .ok (part.tag + 1, some bits.octets)", "any point form"),
    ("KM5", "    if part.kind ≠ .contextTag ∨ !part.constructed ∨ part.tag < nextTag then .error .malformed",
     "    if part.kind ≠ .contextTag ∨ !part.constructed ∨ part.tag + 1 < nextTag then .error .malformed",
     "repeated [0]/[1]"),
    ("KM6", "            if parts.length ≠ 1 then none else some .ed25519",
     "            some .ed25519", "Ed25519 with parameters"),
    ("KM7", "                | some curve => if curve = OID_SECP256R1 then some .p256 else some .other",
     "                | some curve => some .p256", "any named curve read as P-256"),
    ("KM8", "      if v ≠ EC_KEY_VERSION ∨ s.length ≠ PRIVATE_KEY_OCTETS then .error .malformed",
     "      if s.length ≠ PRIVATE_KEY_OCTETS then .error .malformed", "any ECPrivateKey version"),
    ("KM9", "                | .p256 => p256Key p", "                | .p256 => ed25519Key p", "P-256 key read as Ed25519"),
    ("KM10", "                  | some head => if head ≠ UNCOMPRESSED then .error .malformed else .ok (part.tag + 1, some bits.octets)",
     "                  | some head => if head ≠ UNCOMPRESSED then .error .malformed else .ok (part.tag + 1, publicKey)",
     "carried public key dropped"),
    ("KM11", "          let po := if universal f3 TAG_OCTET_STRING false then valueBytes der f3 else none",
     "          let po := if universal f3 TAG_BIT_STRING false then valueBytes der f3 else none",
     "private key read from a BIT STRING"),
    ("KM12", "    if !universal inner TAG_OCTET_STRING false then .error .malformed",
     "    if false then .error .malformed", "Ed25519 seed of any type"),
    ("KM13", "                if bits.unused ≠ 0 ∨ bits.octets.length ≠ P256_POINT_OCTETS then .error .malformed",
     "                if bits.unused ≠ 0 then .error .malformed", "public point of any length"),
    ("KM14", "  match readDer der with\n  | none => .error .malformed\n  | some root =>",
     "  match readItem der 1 (der.length + 1) with\n  | none => .error .malformed\n  | some root =>",
     "trailing data after the key"),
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
    base = scratch / "Pkcs8_base.lean"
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
        copy = scratch / f"Pkcs8_{ident}.lean"
        copy.write_text(joined([texts[0].replace(old, new)] + texts[1:]), encoding="utf-8", newline="\n")
        results.append((ident, "lean-rejected" if check(here, copy) else "survived", what))
        print(ident, results[-1][1], flush=True)
        copy.unlink()
    for r in results:
        print(" | ".join(r))
    sys.exit(0 if base_ok and all(r[1] == "lean-rejected" for r in results) else 1)


if __name__ == "__main__":
    main()
