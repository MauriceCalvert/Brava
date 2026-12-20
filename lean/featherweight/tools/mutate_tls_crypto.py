"""Mutation check of tools/check_tls_crypto.py.

Each mutant is one textual change to a Brava source the checker reads. It is
applied to a copy of the sources under SCRATCH (never the live tree); the
checker then runs on the copy. The outcome is

  pin-rejected   the checker refuses the source (a pinned statement differs)
  lean-rejected  the checker writes its file and `lake env lean` fails on it
  survived       the generated file still checks (the mutation is not seen)

Usage (from lean/featherweight): python tools/mutate_tls_crypto.py REPO_ROOT SCRATCH [ID,ID,...]
One `lean` process at a time.

Further mutants live in tools/mutants_*.py (AES/GCM, SHA-512, Field25519 and
Ed25519). Each module defines FILES (the sources its checker reads) and
MUTANTS: tuples (id, file, old, new, what, checker), where checker is the
checker script that reads the mutated copy (it is run as
`checker ROOT OUT.lean`).
"""
import importlib
import shutil
import subprocess
import sys
from pathlib import Path

FILES = ["standard_source/Hash/hash.brava", "standard_source/NetTlsKeys/net_tls_keys.brava",
         "standard_source/Crypto/crypto.brava", "standard_source/ChaChaCore/chacha_core.brava",
         "standard_source/NetChacha20/net_chacha_20.brava", "standard_source/Poly1305Core/poly_1305_core.brava",
         "standard_source/NetChachaAead/net_chacha_aead.brava"]
H, K, CC, C20, P, A = FILES[0], FILES[1], FILES[3], FILES[4], FILES[5], FILES[6]

MUTANTS = [
    ("S1", H, "rotr_32(x15, 7)", "rotr_32(x15, 8)", "SHA-256 sigma0 rotation 7 -> 8"),
    ("S2", H, "bit_and(bit_xor(ve, Word64(0xFFFF_FFFF)), vg))", "bit_and(bit_xor(ve, Word64(0xFFFF_FFFF)), vh))",
     "Ch reads h for g"),
    ("S3", H, "Word64(0x428A_2F98)", "Word64(0x428A_2F99)", "K[1] off by one"),
    ("S4", H, "mutable h0: Word64 = 0x6A09_E667\n", "mutable h0: Word64 = 0x6A09_E668\n", "H0[0] off by one"),
    ("S5", H, "            return 128", "            return 127", "padding marker octet 0x80 -> 0x7F"),
    ("H1", H, "Word64(0x36)", "Word64(0x35)", "HMAC ipad 0x36 -> 0x35"),
    ("H2", H, "difference = bit_or(difference,", "difference = bit_and(difference,", "constant_time_equal ORs -> ANDs"),
    ("H3", K, "MAX_HKDF_BLOCKS = 255", "MAX_HKDF_BLOCKS = 256", "HKDF block bound 255 -> 256"),
    ("H4", K, "previous = block.bytes", "previous = info", "HKDF T(i) chained on info (pinned)"),
    ("C1", CC, "SECOND_ROTATION: Rotation = 12", "SECOND_ROTATION: Rotation = 13", "quarter round rotation 12 -> 13"),
    ("C2", CC, "quarter_round(mutable state, 2, 7, 12, 13)", "quarter_round(mutable state, 2, 7, 12, 14)",
     "diagonal round index 13 -> 14"),
    ("C3", CC, "CHACHA_CONST_2: Word32 = 0x79622D32", "CHACHA_CONST_2: Word32 = 0x79622D33", "constant 'y-b2' off by one"),
    ("C4", C20, "shift_left(Word32(bytes[skip + 3]), OCTET_BITS * 2)", "shift_left(Word32(bytes[skip + 3]), OCTET_BITS * 3)",
     "read_word_le octet 3 shift 16 -> 24"),
    ("C5", C20, "if through - used > CHACHA_BLOCK_BYTES", "if through - used >= CHACHA_BLOCK_BYTES",
     "xor_stream piece bound > -> >= (pinned)"),
    ("P1", P, "CLAMP_B: Word64 = 0x3FFFF03", "CLAMP_B: Word64 = 0x3FFFF07", "clamp mask limb 1"),
    ("P2", P, "mul_a: Word64 = sum_a * ra + sum_b * se + sum_c * sd", "mul_a: Word64 = sum_a * ra + sum_b * se + sum_c * sc",
     "add_block product term sd -> sc"),
    ("P3", P, "next_a: Word64 = aa + MODULUS_FOLD", "next_a: Word64 = aa + 4", "final reduction adds 4, not 5"),
    ("P4", P, "return bit_xor(original, bit_and(", "return bit_or(original, bit_and(", "choose xor -> or"),
    ("P5", P, "LIMB_BITS - spill, spill)", "LIMB_BITS - spill, spill + 1)", "final_tag pack shift 6 -> 7"),
    ("A1", A, "return Byte(POLY_BLOCK_BYTES - last)", "return Byte(POLY_BLOCK_BYTES - last + 1)", "padding one octet long"),
    ("A2", A, "rest = shift_right(rest, OCTET_BITS)", "rest = shift_right(rest, 7)", "length_le shift 8 -> 7"),
    ("A3", A, "associated & repeat(zero, aad_pad) &", "associated & repeat(zero, data_pad) &", "aad padded with the data pad"),
    ("A4", A, "KEY_COUNTER: Word32 = 0", "KEY_COUNTER: Word32 = 1", "one-time key from block 1"),
    ("A5", A, "if count(sealed) < POLY_TAG_BYTES", "if count(sealed) <= POLY_TAG_BYTES", "open_record length guard (pinned)"),
]


CHECKER = "check_tls_crypto.py"


def all_mutants(here):
    """The mutants above plus those of every tools/mutants_*.py module."""
    files, mutants = list(FILES), [m + (CHECKER,) for m in MUTANTS]
    sys.path.insert(0, str(here))
    for module in sorted(here.glob("mutants_*.py")):
        mod = importlib.import_module(module.stem)
        files += [f for f in mod.FILES if f not in files]
        mutants += list(mod.MUTANTS)
    return files, mutants


def main():
    root, scratch = Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve()
    here = Path(__file__).resolve().parent
    only = set(sys.argv[3].split(",")) if len(sys.argv) > 3 else None
    results = []
    files, mutants = all_mutants(here)
    for ident, rel, old, new, what, checker in mutants:
        if only and ident not in only:
            continue
        work = scratch / ident
        if work.exists():
            shutil.rmtree(work)
        for f in files:
            (work / f).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(root / f, work / f)
        text = (work / rel).read_text(encoding="utf-8")
        if text.count(old) != 1:
            results.append((ident, "no-match", what))
            continue
        (work / rel).write_text(text.replace(old, new), encoding="utf-8", newline="")
        out = work / "Source.lean"
        gen = subprocess.run([sys.executable, str(here / checker), str(work), str(out)],
                             capture_output=True, text=True)
        if gen.returncode != 0:
            results.append((ident, "pin-rejected", what))
            continue
        lean = subprocess.run(["lake", "env", "lean", str(out)], cwd=here.parent, capture_output=True, text=True,
                              encoding="utf-8", errors="replace")
        failed = lean.returncode != 0 or "error" in lean.stdout
        results.append((ident, "lean-rejected" if failed else "survived", what))
        print(ident, results[-1][1], flush=True)
    for r in results:
        print(" | ".join(r))
    sys.exit(0 if all(r[1].endswith("rejected") for r in results) else 1)


if __name__ == "__main__":
    main()
