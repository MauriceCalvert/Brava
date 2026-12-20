"""Model mutants of NetCrypto/P256Sign.lean (finding #2240).

Each mutant changes one definition of the signing model; the proofs of
the file must then fail. Applied to a copy under SCRATCH (never the live
tree) and checked with `lake env lean`; one `lean` process at a time.

Usage (from lean/featherweight): python tools/p256_sign_model_mutants.py SCRATCH [ID,ID,...]
Exit 0 only when every mutant is rejected.
"""
import subprocess
import sys
from pathlib import Path

MODEL = "NetCrypto/P256Sign.lean"

MUTANTS = [
    ("LM1", "  let firstKey := hmac4 hmac initialKey initialValue [0] seed",
     "  let firstKey := hmac4 hmac initialKey initialValue [1] seed", "nonce_start step d separator 0x01"),
    ("LM2", "  let nextKey := hmac4 hmac state.key state.value [0] []",
     "  let nextKey := hmac4 hmac state.key state.value [] []", "nonce_reseed without 0x00"),
    ("LM3", "def nonceCandidate (state : Drbg) : Drbg := ⟨state.key, hmac state.key state.value⟩",
     "def nonceCandidate (state : Drbg) : Drbg := ⟨state.key, state.value⟩", "nonce_candidate does not advance V"),
    ("LM4", "          let s := c ^ (n - 2) % n * ((e + r * d % n) % n) % n",
     "          let s := c ^ (n - 1) % n * ((e + r * d % n) % n) % n", "nonce inverted with n - 1"),
    ("LM5", "          let s := c ^ (n - 2) % n * ((e + r * d % n) % n) % n",
     "          let s := c ^ (n - 2) % n * ((e + d % n) % n) % n", "s without r"),
    ("LM6", "  let added := addC b doubled base", "  let added := addC b acc base", "ladder adds to the undoubled value"),
    ("LM7", "def chooseC (l r : F × F × F) (bit : Bool) : F × F × F := if bit then r else l",
     "def chooseC (l r : F × F × F) (bit : Bool) : F × F × F := if bit then l else r", "ladder selection inverted"),
    ("LM8", "  | some signature => if verify signature then some signature else none",
     "  | some signature => some signature", "verify-after-sign dropped"),
    ("LM9", "  | (x, y, z) => if z = 0 then none else some (x * inv z, y * inv z)",
     "  | (x, y, z) => if z = 0 then none else some (x * inv z, y * inv z * inv z)", "affine y over Z^2"),
    ("LM10", "  bits.foldl (ladderCStep b base) (0, 1, 0)", "  bits.foldl (ladderCStep b base) (1, 1, 0)",
     "ladder starts at (1 : 1 : 0)"),
]


def main():
    here = Path(__file__).resolve().parent.parent
    scratch = Path(sys.argv[1]).resolve()
    only = set(sys.argv[2].split(",")) if len(sys.argv) > 2 else None
    text = (here / MODEL).read_text(encoding="utf-8")
    scratch.mkdir(parents=True, exist_ok=True)
    results = []
    for ident, old, new, what in MUTANTS:
        if only and ident not in only:
            continue
        if text.count(old) != 1:
            results.append((ident, "no-match", what))
            continue
        copy = scratch / f"P256Sign_{ident}.lean"
        copy.write_text(text.replace(old, new), encoding="utf-8", newline="\n")
        run = subprocess.run(["lake", "env", "lean", str(copy)], cwd=here, capture_output=True, text=True,
                             encoding="utf-8", errors="replace")
        failed = run.returncode != 0 or "error" in run.stdout
        results.append((ident, "lean-rejected" if failed else "survived", what))
        print(ident, results[-1][1], flush=True)
        copy.unlink()
    for r in results:
        print(" | ".join(r))
    sys.exit(0 if all(r[1] == "lean-rejected" for r in results) else 1)


if __name__ == "__main__":
    main()
