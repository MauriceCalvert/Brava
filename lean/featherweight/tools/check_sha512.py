"""Check the Brava SHA-512 source against the Lean model NetCrypto/Sha512Impl.lean.

The checker reads standard_source/Hash/hash.brava. For sha_512 (the Digest
wrapper), sha_512_bytes, add_64, rotr_64, word_64_at, words_64_bytes and
k_512 it

* requires the statements to match a pinned list (exact text, or `~PREFIX`
  when the rest of the statement is translated);
* translates the arithmetic into a Lean term over Nat, with package
  constants evaluated from the source, and writes a theorem that the Lean
  model definition equals the translation (`rfl`).

The helpers SHA-512 shares with SHA-256 (padded_byte, byte_at, word_at,
low_byte, low_byte_word) are checked by check_tls_crypto.py.

The source adapter checks segmented message reads. The split-word
addition is translated directly and proved equal to addition modulo
2^64 on Word64 inputs.

Usage: python check_sha512.py REPO_ROOT OUT.lean [--compare]
The generated file is kept as NetCrypto/Sha512Source.lean, so
`lake build NetCrypto` re-proves it; `--compare` fails when the sources
no longer generate exactly that file.
"""
import argparse
import re
from pathlib import Path

from check_tls_crypto import (Expr, Run, Section, body, constants, loop, pinned, require, ret, rng,
                              statements, theorem, normalize_segmented_hash)

VARS = "NetCrypto.Sha512Spec.Vars"
TUPLE = ("(fun (x : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) => "
         "(⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2⟩ : "
         f"{VARS}))")


def strip_comments(text):
    """Drop trailing `# ...` comments (the source has no `#` inside strings here)."""
    return "\n".join(re.sub(r"\s+#.*$", "", line) if not line.strip().startswith("#") else line
                     for line in text.split("\n"))


def sha512_section(hash_src):
    const = constants(hash_src)
    sec = Section(const, {"rotr_64": "rotr64", "add_64": "add64", "low_byte": "lowByte", "word_at": "at1",
                          "padded_byte": "paddedByte", "word_64_at": "word64At", "k_512": "k512",
                          "sha_512_bytes": "sha512Bytes", "words_64_bytes": "words64Bytes",
                          "add_with_carry": "addWithCarry"}, fields={"bytes": "bytes"})
    out = []
    # sha_512: the Digest wrapper over sha_512_bytes
    m = re.search(r"\n    function sha_512\((.*?)\) return", hash_src)
    require(m and m.group(1) == "data: List(Byte)", "the first sha_512 takes data: List(Byte)")
    pinned(hash_src, "sha_512", ["return Digest(bytes = sha_512_bytes(data))"])
    ad = pinned(hash_src, "add_64", [
        "HALF_MASK: Word64 = 0xFFFF_FFFF",
        "~low: Word64 = ", "~carry: Word64 = ", "~high: Word64 = ", "~return ",
    ])
    expression = ret(ad[1:], {"a": "a", "b": "b", "HALF_MASK": "4294967295"}, sec)
    out.append(
        "theorem add_64_src (a b : Nat) (ha : a < 2^64) (hb : b < 2^64) : add64 a b = " +
        expression + " := by\n"
        "  have within_carry : ¬ 1 < (a + b) / 2^64 := by omega\n"
        "  simp only [add64, addWithCarry, Nat.add_zero, within_carry, ite_false]\n"
        "  exact (NetCrypto.HashInputs.add_halves a b ha hb).symm\n"
    )
    # rotr_64
    ro = pinned(strip_comments(hash_src), "rotr_64", ["~back: Rotation64 = ", "~ones: Word64 = ",
                                                       "~mask: Word64 = ", "~low: Word64 = ", "~return "])
    out.append(theorem("rotr_64_src", "(x n : Nat)", "rotr64 x n", ret(ro, {"x": "x", "n": "n"}, sec)))
    # word_64_at
    wa = statements(body(hash_src, "word_64_at"))
    require(len(wa) == 1 and wa[0].startswith("return "), "word_64_at: one return")
    env = {"data": "data", "n": "n", "total": "total", "bit_count": "bitCount", "first": "first"}
    out.append(theorem("word_64_at_src", "(data : List Nat) (n total bitCount first : Nat)",
                       "word64At data n total bitCount first", ret(wa, env, sec)))
    # words_64_bytes
    wb = pinned(hash_src, "words_64_bytes", ["mutable out: List(Byte) = List()", "for word_value in words"]
                + ["~out = "] * 8 + ["end for", "result: List(Byte) = out", "return result"])
    step = loop(wb[2:10], {"out": "out", "word_value": "w"}, sec, ["out"])
    out.append(theorem("words_64_bytes_src", "(ws : List Nat)", "words64Bytes ws",
                       f"ws.foldl (fun out w => {step}) []"))
    # k_512
    k = statements(body(hash_src, "k_512"))
    require(len(k) == 1 and k[0].startswith("return List("), "k_512: one list")
    out.append(theorem("k_512_src", "", "k512", ret(k, {}, sec)))
    # sha_512_bytes
    pin = ["k_words: List(Word64) = k_512()", "data_count: Offset = count(data)", "~bit_count: Word64 = ",
           "~block_count: Offset = ", "~total: Position = "] + ["~mutable h%d: Word64 = " % i for i in range(8)] + [
        "for blk in 1..block_count", "mutable schedule: List(Word64) = List()", "for t in 1..16", "~schedule = ",
        "end for", "for t in 17..80", "~x15: Word64 = ", "~x2: Word64 = ", "~s0: Word64 = ", "~s1: Word64 = ",
        "~schedule = ", "end for"] + ["mutable v%s: Word64 = h%d" % (c, i) for i, c in enumerate("abcdefgh")] + [
        "for t in 1..80", "~big_s1: Word64 = ", "~choice: Word64 = ", "~temp1: Word64 = ", "~big_s0: Word64 = ",
        "~majority: Word64 = ", "~temp2: Word64 = "] + ["~v%s = " % c for c in "hgfedcba"] + ["end for"] + [
        "~h%d = " % i for i in range(8)] + ["end for", "return words_64_bytes(List(h0, h1, h2, h3, h4, h5, h6, h7))"]
    sb = pinned(hash_src, "sha_512_bytes", pin)
    r = Run({"data": "data", "data_count": "n"}, sec)
    r.run(sb[2:13])
    prelude, init = r.lets, [r.env[f"h{i}"] for i in range(8)]
    names = {"bit_count": r.env["bit_count"], "block_count": r.env["block_count"], "total": r.env["total"]}
    out.append(theorem(
        "sha_512_bytes_src", "(data : List Nat)", "sha512Bytes data",
        "(let n := data.length; " + "; ".join(prelude) + f"; let h := "
        f"(List.range' 1 {names['block_count']}).foldl (blockStep data n {names['total']} {names['bit_count']}) "
        f"(⟨{', '.join(init)}⟩ : {VARS}); words64Bytes [h.a, h.b, h.c, h.d, h.e, h.f, h.g, h.h])"))
    env = {"data": "data", "data_count": "n", "total": "total", "bit_count": "bitCount", "blk": "blk",
           "t": "t", "schedule": "schedule"}
    step = loop(sb[16:17], env, sec, ["schedule"])
    out.append(theorem("schedule_init_src", "(data : List Nat) (n total bitCount blk : Nat)",
                       "scheduleInit data n total bitCount blk",
                       f"{rng(sb[15], const)}.foldl (fun schedule t => {step}) []"))
    step = loop(sb[19:24], {"schedule": "s", "t": "t"}, sec, ["schedule"])
    out.append(theorem("schedule_step_src", "(s : List Nat) (t : Nat)", "scheduleStep s t", step))
    env = {"k_words": "k", "schedule": "s", "t": "t"}
    env.update({f"v{c}": f"v.{c}" for c in "abcdefgh"})
    step = loop(sb[34:48], env, sec, [f"v{c}" for c in "abcdefgh"])
    out.append(theorem("round_src", f"(k s : List Nat) (v : {VARS}) (t : Nat)", "roundI k s v t",
                       f"{TUPLE} {step}"))
    env = {f"h{i}": f"h.{c}" for i, c in enumerate("abcdefgh")}
    env.update({f"v{c}": f"v.{c}" for c in "abcdefgh"})
    fin = loop(sb[49:57], env, sec, [f"h{i}" for i in range(8)])
    require(sb[14] == "mutable schedule: List(Word64) = List()" and rng(sb[18], const) == "(List.range' 17 64)"
            and rng(sb[33], const) == "(List.range' 1 80)", "sha_512_bytes loops")
    out.append(theorem(
        "block_step_src", f"(data : List Nat) (n total bitCount : Nat) (h : {VARS}) (blk : Nat)",
        "blockStep data n total bitCount h blk",
        "(let s := (List.range' 17 64).foldl scheduleStep (scheduleInit data n total bitCount blk); "
        "let v := (List.range' 1 80).foldl (roundI k512 s) h; "
        f"{TUPLE} {fin})"))
    return out


HEADER = """import NetCrypto.Sha512Impl
import NetCrypto.HashInputs
/-! Generated by tools/check_sha512.py from the SHA-512 functions of
standard_source/Hash/hash.brava. Each theorem states that a Lean model
definition of `Sha512Impl` is the translation of the source text
(package constants replaced by their values). -/
namespace NetCrypto.Sha512Source
open NetCrypto.Sha512Impl
open NetCrypto.Sha256Impl (paddedByte at1 lowByte)

"""


def generate(root):
    text = (root / "standard_source/Hash/hash.brava").read_text(encoding="utf-8").replace("\r\n", "\n")
    return HEADER + "\n".join(sha512_section(normalize_segmented_hash(text))) + "\nend NetCrypto.Sha512Source\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("root", type=Path, help="the repository root")
    parser.add_argument("proof", type=Path)
    parser.add_argument("--compare", action="store_true",
                        help="do not write: fail unless PROOF is exactly what the sources generate")
    args = parser.parse_args()
    text = generate(args.root)
    if args.compare:
        have = args.proof.read_text(encoding="utf-8") if args.proof.exists() else ""
        require(have == text, f"{args.proof} is not what the sources generate: regenerate it")
        print(f"{args.proof} matches the sources")
        return
    args.proof.write_text(text, encoding="utf-8", newline="\n")
    print(f"wrote {args.proof}")


if __name__ == "__main__":
    main()
