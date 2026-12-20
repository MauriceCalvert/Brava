"""Model mutants of NetCrypto/Ed25519Sign.lean (finding #2241).

Each mutant changes one definition of the signing model; the proofs of
the file must then fail. Applied to a copy under SCRATCH (never the live
tree) and checked with `lake env lean`; one `lean` process at a time.

Usage (from lean/featherweight): python tools/ed25519_sign_model_mutants.py SCRATCH [ID,ID,...]
Exit 0 only when every mutant is rejected and the unmutated copy checks.
"""
import subprocess
import sys
from pathlib import Path

MODEL = "NetCrypto/Ed25519Sign.lean"

MUTANTS = [
    ("EM1", "  let first := octetAt low 1 &&& 248", "  let first := octetAt low 1 &&& 252", "pruning keeps bit 2"),
    ("EM2", "  let last := (octetAt low 32 &&& 63) ||| 64", "  let last := (octetAt low 32 &&& 127) ||| 64",
     "pruning keeps bit 255"),
    ("EM3", "  (choosePoint st.1 (addPoints st.1 st.2.1 twiceD) flag, addPoints st.2.1 st.2.1 twiceD, st.2.2 >>> 1)",
     "  (choosePoint (addPoints st.1 st.2.1 twiceD) st.1 flag, addPoints st.2.1 st.2.1 twiceD, st.2.2 >>> 1)",
     "ladder selection inverted"),
    ("EM4", "  let sign := (octetAt xOctets 1 &&& 1) <<< 7", "  let sign := (octetAt yOctets 1 &&& 1) <<< 7",
     "sign bit from y"),
    ("EM5", "  let difference := addOctets digit (octetAt order index ^^^ 255) (st.2.1 ^^^ 1)",
     "  let difference := addOctets digit (octetAt order index ^^^ 255) st.2.1", "borrow chain not complemented"),
    ("EM6", "  selectScalar r.2.2.1 r.2.2.2 (255 * r.2.1)", "  selectScalar r.2.2.2 r.2.2.1 (255 * r.2.1)",
     "reduction selection inverted"),
    ("EM7", "  addScalar result result ((octet >>> (7 - bit)) &&& 1)", "  addScalar result result ((octet >>> bit) &&& 1)",
     "reduce_scalar bits least significant first"),
    ("EM8", "  (List.range' 0 8).foldl (reduceBit (octetAt bytes (bytes.length + 1 - index))) result",
     "  (List.range' 0 8).foldl (reduceBit (octetAt bytes index)) result", "reduce_scalar octets least significant first"),
    ("EM9", "  addScalar (addScalar result result 0) (selectScalar left zeroScalar (255 * ((octet >>> (7 - bit)) &&& 1))) 0",
     "  addScalar result (selectScalar left zeroScalar (255 * ((octet >>> (7 - bit)) &&& 1))) 0",
     "multiply_scalar without the doubling"),
    ("EM10", "  let pfx := expanded.drop (expanded.length - 32)", "  let pfx := expanded.take 32",
     "nonce prefix from the low half"),
    ("EM11", "  let challenge := Sha512Impl.sha512Bytes (commitment ++ publicKey ++ message)",
     "  let challenge := Sha512Impl.sha512Bytes (publicKey ++ commitment ++ message)", "k = H(A || R || M)"),
    ("EM12", "  let sig := commitment ++ addScalar nonce product 0", "  let sig := commitment ++ addScalar nonce product 1",
     "S = r + k s + 1"),
    ("EM13", "  if verifyEd25519 publicKey message sig then some sig else none", "  some sig",
     "verify-after-sign dropped"),
    ("EM14", "def addOctets (left right carry : Nat) : Nat := ((left &&& 255) + (right &&& 255) + (carry &&& 1)) &&& 511",
     "def addOctets (left right carry : Nat) : Nat := ((left &&& 255) + (right &&& 255) + (carry &&& 1)) &&& 255",
     "add_octets drops the carry out"),
    ("EM15", "  (choosePoint st.1 (addPoints st.1 st.2.1 twiceD) flag, addPoints st.2.1 st.2.1 twiceD, st.2.2 >>> 1)",
     "  (choosePoint st.1 (addPoints st.1 st.2.1 twiceD) flag, addPoints st.2.1 st.1 twiceD, st.2.2 >>> 1)",
     "ladder doubling replaced"),
    ("EM16", "    output ++ [octetAt right index ^^^ ((octetAt left index ^^^ octetAt right index) &&& mask)]) []",
     "    output ++ [octetAt right index ^^^ (octetAt left index &&& mask)]) []", "select_scalar mask without the xor"),
]


def check(here, copy):
    run = subprocess.run(["lake", "env", "lean", str(copy)], cwd=here, capture_output=True, text=True,
                         encoding="utf-8", errors="replace")
    return run.returncode != 0 or "error" in run.stdout


def main():
    here = Path(__file__).resolve().parent.parent
    scratch = Path(sys.argv[1]).resolve()
    only = set(sys.argv[2].split(",")) if len(sys.argv) > 2 else None
    text = (here / MODEL).read_text(encoding="utf-8")
    scratch.mkdir(parents=True, exist_ok=True)
    base = scratch / "Ed25519Sign_base.lean"
    base.write_text(text, encoding="utf-8", newline="\n")
    base_ok = not check(here, base)
    base.unlink()
    print("unmutated", "checks" if base_ok else "FAILS", flush=True)
    results = []
    for ident, old, new, what in MUTANTS:
        if only and ident not in only:
            continue
        if text.count(old) != 1:
            results.append((ident, "no-match", what))
            continue
        copy = scratch / f"Ed25519Sign_{ident}.lean"
        copy.write_text(text.replace(old, new), encoding="utf-8", newline="\n")
        results.append((ident, "lean-rejected" if check(here, copy) else "survived", what))
        print(ident, results[-1][1], flush=True)
        copy.unlink()
    for r in results:
        print(" | ".join(r))
    sys.exit(0 if base_ok and all(r[1] == "lean-rejected" for r in results) else 1)


if __name__ == "__main__":
    main()
