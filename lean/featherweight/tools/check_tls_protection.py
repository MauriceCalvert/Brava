"""Source link for NetCrypto/TlsProtectionImpl.lean.

Reads standard_source/NetTlsProtection/net_tls_protection.brava,
standard_source/NetTlsKeys/net_tls_keys.brava,
standard_source/NetTlsRecord/net_tls_record.brava and
standard_source/NetChacha20/net_chacha_20.brava, and requires (exactly,
statement by statement):

* `new_protection`: both cipher branches (`aes128_key(material.key)` for
  Aes128Gcm, `chacha20_key(material.key)` for Chacha20Poly1305), each
  storing its key in the matching CipherKey variant;
* `protect` and `authenticate`: AesCipher calls `AesGcmCore.seal` /
  `AesGcmCore.open_record`, ChachaKey calls `NetChachaAead.seal_record` /
  `NetChachaAead.open_record`, each with (key, nonce, payload, header);
* the `CipherKey` and `RecordCipher` types;
* `record_material`: the key length per cipher and the 12-octet IV;
* `chacha20_key`, the `Chacha20Key` constructor (`material = bytes`) and
  its single field, and that `keystream_block` reads `key.material` and
  `xor_stream` passes its key on (the forms `TlsCryptoSource` models);
* `record_nonce`.

It then writes `TlsProtectionSource.lean`: the package constants these
functions use, evaluated from the sources, substituted into the Lean
models and checked by `rfl`. A changed constant fails in Lean; a changed
statement fails here.

Usage: python check_tls_protection.py REPO_ROOT OUT.lean [--compare]
"""
import argparse
import re
from pathlib import Path

from check_tls_crypto import body, constants, pinned, require, statements

PROTECTION = "standard_source/NetTlsProtection/net_tls_protection.brava"
KEYS = "standard_source/NetTlsKeys/net_tls_keys.brava"
RECORD = "standard_source/NetTlsRecord/net_tls_record.brava"
CHACHA = "standard_source/NetChacha20/net_chacha_20.brava"


def strip_comments(text):
    return "\n".join(re.sub(r"\s+#.*$", "", line) if not line.strip().startswith("#") else line
                     for line in text.split("\n"))


def constructor(source, name):
    m = re.search(r"\n(\s*)constructor " + name + r"\((.*?)\) require none is\n(.*?)\n\1end " + name + r"\n",
                  source, re.S)
    require(m, f"constructor {name} not found")
    return m.group(2), statements(m.group(3))


def generate(root):
    read = lambda rel: strip_comments((root / rel).read_text(encoding="utf-8").replace("\r\n", "\n"))
    prot, keys, rec, cha = read(PROTECTION), read(KEYS), read(RECORD), read(CHACHA)

    # ------------------------------------------------------ NetTlsProtection
    pinned(prot, "new_protection", [
        "material: @RecordMaterial = record_material(traffic, cipher)", "if not material?", "return NONE", "end if",
        "case cipher is",
        "when Aes128Gcm", "key: @AesKey = aes128_key(material.key)", "if key?",
        "return RecordProtector(AesCipher(aes = key), traffic, cipher, material.iv, FIRST_SEQUENCE)", "end if",
        "when Chacha20Poly1305", "key: @Chacha20Key = chacha20_key(material.key)", "if key?",
        "return RecordProtector(ChachaKey(chacha = key), traffic, cipher, material.iv, FIRST_SEQUENCE)", "end if",
        "end case", "return NONE"])
    pinned(prot, "protect", [
        "case keys is", "when AesCipher", "return AesGcmCore.seal(keys.aes, nonce, inner, header)",
        "when ChachaKey", "return NetChachaAead.seal_record(keys.chacha, nonce, inner, header)", "end case"])
    pinned(prot, "authenticate", [
        "case keys is", "when AesCipher", "return AesGcmCore.open_record(keys.aes, nonce, sealed, header)",
        "when ChachaKey", "return NetChachaAead.open_record(keys.chacha, nonce, sealed, header)", "end case"])
    require(re.search(r"^    type CipherKey is \(AesCipher\(aes: AesKey\), ChachaKey\(chacha: Chacha20Key\)\)$",
                      prot, re.M), "CipherKey")
    # the protected payload and header reach `protect`/`authenticate` in this order
    require("protected: @List(Byte) = protect(session.keys, nonce, inner, header)"
            in statements(body(prot, "protect_record")), "protect_record calls protect")
    require("cleartext: @List(Byte) = authenticate(session.keys, nonce, sealed, outer.associated_data)"
            in statements(body(prot, "open_protected")), "open_protected calls authenticate")
    require("nonce: @List(Byte) = record_nonce(session.iv, Word64(sequence))"
            in statements(body(prot, "protect_record")), "protect_record nonce")
    require("nonce: @List(Byte) = record_nonce(session.iv, Word64(sequence))"
            in statements(body(prot, "open_protected")), "open_protected nonce")

    # ------------------------------------------------------------ NetTlsKeys
    require(re.search(r"^    type RecordCipher is \(Aes128Gcm, Chacha20Poly1305\)$", keys, re.M), "RecordCipher")
    pinned(keys, "record_material", [
        "empty: List(Byte) = List()", "key_bytes: KeyOutputLength = AES128_KEY_BYTES",
        "if cipher == Chacha20Poly1305", "key_bytes = CHACHA20_KEY_BYTES", "end if",
        "key: @List(Byte) = expand_label(secret, KEY_LABEL, empty, key_bytes)",
        "iv: @List(Byte) = expand_label(secret, IV_LABEL, empty, TLS_RECORD_IV_BYTES)",
        "if key? and iv?", "return RecordMaterial(key = key, iv = iv)", "end if", "return NONE"])
    kc = constants(keys)

    # ------------------------------------------------------------ NetChacha20
    pinned(cha, "chacha20_key", ["if count(bytes) <> CHACHA20_KEY_BYTES", "return NONE", "end if",
                                 "return Chacha20Key(bytes)"])
    params, init = constructor(cha, "Chacha20Key")
    require(params == "bytes: List(Byte)" and init == ["material = bytes"], "Chacha20Key constructor")
    fields = re.search(r"\n        end Chacha20Key\n\n(.*?)\n    end Chacha20Key\n", cha, re.S)
    require(fields and statements(fields.group(1)) == ["material: List(Byte)"], "Chacha20Key fields")
    require("material: List(Byte) = key.material" in statements(body(cha, "keystream_block")),
            "keystream_block reads key.material")
    require("block: @List(Byte) = keystream_block(key, nonce, counter)" in statements(body(cha, "xor_stream")),
            "xor_stream passes its key to keystream_block")
    cc = constants(cha)

    # ------------------------------------------------------------ NetTlsRecord
    pinned(rec, "record_nonce", [
        "if count(static_iv) <> NONCE_BYTES", "return NONE", "end if",
        "remaining: Word64 = sequence", "suffix: List(Byte) = List()",
        "for i in 1..SEQUENCE_BYTES",
        "position: @ElementCount = ElementCount'try(NONCE_BYTES - i + 1)", "if not position?", "return NONE", "end if",
        "iv_octet: @Byte = get(static_iv, position)", "if not iv_octet?", "return NONE", "end if",
        "low: Word64 = bit_and(remaining, OCTET_MASK)",
        "suffix = prepend(suffix, bit_xor(iv_octet, Byte(low)))",
        "remaining = shift_right(remaining, OCTET_BITS)", "end for",
        "return left(static_iv, NONCE_PREFIX_BYTES) & suffix"])
    rc = constants(rec)
    nb, sb, pb, mask, bits = (rc(n) for n in ("NONCE_BYTES", "SEQUENCE_BYTES", "NONCE_PREFIX_BYTES",
                                              "OCTET_MASK", "OCTET_BITS"))

    out = [HEADER]
    out.append("/-- `AES128_KEY_BYTES`, `CHACHA20_KEY_BYTES` (NetTlsKeys) and `TLS_RECORD_IV_BYTES`: the key\n"
               "and IV lengths `record_material` asks HKDF for. -/")
    out.append(f"theorem record_material_lengths : ({kc('AES128_KEY_BYTES')} : Nat) = 16 ∧ "
               f"({kc('CHACHA20_KEY_BYTES')} : Nat) = 32 ∧ ({kc('TLS_RECORD_IV_BYTES')} : Nat) = 12 := "
               "⟨rfl, rfl, rfl⟩\n")
    out.append("theorem chacha20_key_src (bytes : List Nat) :\n    chacha20Key bytes =\n"
               f"      (if bytes.length ≠ {cc('CHACHA20_KEY_BYTES')} then none else some bytes) := rfl\n")
    out.append("theorem new_key_src (material : List Nat) (cipher : RecordCipher) :\n"
               "    newKey material cipher =\n"
               "      (match cipher with\n"
               "       | .aes128Gcm => (match AesImpl.aes128Key material with | some key => some (.aes key) | none => none)\n"
               "       | .chacha20Poly1305 => (match chacha20Key material with | some key => some (.chacha key) | none => none))"
               " := by\n  cases cipher <;> rfl\n")
    out.append("theorem protect_src (k : CipherKey) (nonce inner header : List Nat) :\n"
               "    protect k nonce inner header =\n"
               "      (match k with\n"
               "       | .aes keys => GcmImpl.gcmSeal keys nonce inner header\n"
               "       | .chacha key => AeadImpl.sealRecord key nonce inner header) := by\n  cases k <;> rfl\n")
    out.append("theorem authenticate_src (k : CipherKey) (nonce sealed header : List Nat) :\n"
               "    authenticate k nonce sealed header =\n"
               "      (match k with\n"
               "       | .aes keys => GcmImpl.openRecord keys nonce sealed header\n"
               "       | .chacha key => AeadImpl.openRecord key nonce sealed header) := by\n  cases k <;> rfl\n")
    step = ("(fun (st : Option (Nat × List Nat)) (i : Nat) => match st with\n"
            "        | none => none\n"
            "        | some (remaining, suffix) =>\n"
            f"          if {nb} - i + 1 > 2 ^ 32 then none\n"
            f"          else match get1 iv ({nb} - i + 1) with\n"
            "            | none => none\n"
            f"            | some ivOctet => some (remaining >>> {bits}, (ivOctet ^^^ (remaining &&& {mask})) :: suffix))")
    out.append("theorem record_nonce_src (iv : List Nat) (sequence : Nat) :\n    recordNonce iv sequence =\n"
               f"      (if iv.length ≠ {nb} then none else\n"
               f"        match (List.range' 1 {sb}).foldl {step} (some (sequence, [])) with\n"
               "        | none => none\n"
               f"        | some (_, suffix) => some (iv.take {pb} ++ suffix)) := rfl\n")
    out.append("end NetCrypto.TlsProtectionSource\n")
    return "\n".join(out)


HEADER = """import NetCrypto.TlsProtectionImpl
/-! Generated by tools/check_tls_protection.py from
standard_source/NetTlsProtection/net_tls_protection.brava,
standard_source/NetTlsKeys/net_tls_keys.brava,
standard_source/NetTlsRecord/net_tls_record.brava and
standard_source/NetChacha20/net_chacha_20.brava. The checker pins every
statement of `new_protection`, `protect`, `authenticate`, `record_material`,
`chacha20_key` (with the `Chacha20Key` constructor) and `record_nonce`; each
theorem states that a Lean model definition is that code with the package
constants replaced by their values. -/
namespace NetCrypto.TlsProtectionSource
open NetCrypto.TlsProtectionImpl
"""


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
