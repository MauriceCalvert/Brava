"""Check NetPkcs8 (and the three NetDer readers it adds) against NetCrypto/Pkcs8Impl.lean.

The checker reads standard_source/NetPkcs8/net_pkcs8.brava and
standard_source/NetDer/net_der.brava and requires every statement of
read_pkcs8, key_algorithm, named_curve, ed25519_key and p256_key (NetPkcs8)
and of integer_octets, bit_string and object_identifier (NetDer) to be the
pinned one (Pkcs8Impl transcribes them; the DER reader they build on is
pinned by check_der.py). It reads the constants these use and writes
NetCrypto/Pkcs8Source.lean, which states that each is the model's (`rfl`)
and restates `Pkcs8Sound.readPkcs8_ok_iff` for the pinned model.

Usage (from lean/featherweight):
  python tools/check_pkcs8.py ../.. NetCrypto/Pkcs8Source.lean [--compare]
"""
import re
import sys
from pathlib import Path

from check_p256_core import body, require, statements
from check_rsa import check

PKCS8 = "standard_source/NetPkcs8/net_pkcs8.brava"
DER = "standard_source/NetDer/net_der.brava"

PINNED = {
    (PKCS8, "read_pkcs8"): [
        'root: @DerItem = read_der(der)',
        'if not root? or not universal(root, TAG_SEQUENCE, TRUE)',
        'return Result.Err(error = MalformedPrivateKey)',
        'end if',
        'decoded: @List(DerItem) = bounded_children(der, root, MAX_KEY_FIELDS)',
        'if not decoded?',
        'return Result.Err(error = MalformedPrivateKey)',
        'end if',
        'fields: List(DerItem) = decoded',
        'if count(fields) < KEY_FIELDS',
        'return Result.Err(error = MalformedPrivateKey)',
        'end if',
        'if count(fields) > KEY_FIELDS',
        'extra: DerItem = fields[KEY_FIELDS + 1]',
        'if extra.kind == ContextTag and extra.tag == ATTRIBUTES_TAG and extra.constructed',
        'return Result.Err(error = UnsupportedPrivateKey)',
        'end if',
        'return Result.Err(error = MalformedPrivateKey)',
        'end if',
        'version: @List(Byte) = integer_octets(der, fields[1])',
        'algorithm: @KeyAlgorithm = key_algorithm(der, fields[2])',
        'private_octets: @List(Byte) = NONE',
        'if universal(fields[KEY_FIELDS], TAG_OCTET_STRING, FALSE)',
        'private_octets = value_bytes(der, fields[KEY_FIELDS])',
        'end if',
        'if not version? or version <> VERSION_ZERO or not algorithm? or not private_octets?',
        'return Result.Err(error = MalformedPrivateKey)',
        'end if',
        'case algorithm is',
        'when P256Algorithm',
        'return p256_key(private_octets)',
        'when Ed25519Algorithm',
        'return ed25519_key(private_octets)',
        'when OtherAlgorithm',
        'return Result.Err(error = UnsupportedPrivateKey)',
        'end case',
    ],
    (PKCS8, "key_algorithm"): [
        'if not universal(item, TAG_SEQUENCE, TRUE)',
        'return NONE',
        'end if',
        'decoded: @List(DerItem) = bounded_children(source, item, ALGORITHM_FIELDS)',
        'if not decoded?',
        'return NONE',
        'end if',
        'parts: List(DerItem) = decoded',
        'if count(parts) == 0',
        'return NONE',
        'end if',
        'oid: @List(Byte) = object_identifier(source, parts[1])',
        'if not oid?',
        'return NONE',
        'end if',
        'if oid == OID_ED25519',
        'if count(parts) <> 1',
        'return NONE',
        'end if',
        'return Ed25519Algorithm',
        'end if',
        'if oid == OID_EC_PUBLIC_KEY',
        'if count(parts) <> ALGORITHM_FIELDS',
        'return NONE',
        'end if',
        'curve: @List(Byte) = named_curve(source, parts[ALGORITHM_FIELDS])',
        'if curve? and curve == OID_SECP256R1',
        'return P256Algorithm',
        'end if',
        'end if',
        'return OtherAlgorithm',
    ],
    (PKCS8, "named_curve"): [
        'if not universal(item, TAG_OID, FALSE)',
        'return NONE',
        'end if',
        'return object_identifier(source, item)',
    ],
    (PKCS8, "ed25519_key"): [
        'inner: @DerItem = read_der(private_octets)',
        'if not inner? or not universal(inner, TAG_OCTET_STRING, FALSE)',
        'return Result.Err(error = MalformedPrivateKey)',
        'end if',
        'seed: @List(Byte) = value_bytes(private_octets, inner)',
        'if not seed? or count(seed) <> PRIVATE_KEY_OCTETS',
        'return Result.Err(error = MalformedPrivateKey)',
        'end if',
        'return Result.Ok(value = PrivateKeyMaterial(kind = Ed25519PrivateKey, secret = seed, public_key = NONE))',
    ],
    (PKCS8, "p256_key"): [
        'inner: @DerItem = read_der(private_octets)',
        'if not inner? or not universal(inner, TAG_SEQUENCE, TRUE)',
        'return Result.Err(error = MalformedPrivateKey)',
        'end if',
        'decoded: @List(DerItem) = bounded_children(private_octets, inner, MAX_EC_KEY_FIELDS)',
        'if not decoded?',
        'return Result.Err(error = MalformedPrivateKey)',
        'end if',
        'parts: List(DerItem) = decoded',
        'if count(parts) < EC_KEY_FIELDS',
        'return Result.Err(error = MalformedPrivateKey)',
        'end if',
        'version: @List(Byte) = integer_octets(private_octets, parts[1])',
        'scalar: @List(Byte) = NONE',
        'if universal(parts[EC_KEY_FIELDS], TAG_OCTET_STRING, FALSE)',
        'scalar = value_bytes(private_octets, parts[EC_KEY_FIELDS])',
        'end if',
        'if not version? or version <> EC_KEY_VERSION or not scalar? or count(scalar) <> PRIVATE_KEY_OCTETS',
        'return Result.Err(error = MalformedPrivateKey)',
        'end if',
        'mutable public_key: @List(Byte) = NONE',
        'next_tag: DerTagNumber = EC_PARAMETERS_TAG',
        'for position in EC_KEY_FIELDS + 1..count(parts)',
        'part: DerItem = parts[position]',
        'if part.kind <> ContextTag or not part.constructed or part.tag < next_tag',
        'return Result.Err(error = MalformedPrivateKey)',
        'end if',
        'wrapped: @List(DerItem) = bounded_children(private_octets, part, 1)',
        'if not wrapped? or count(wrapped) <> 1',
        'return Result.Err(error = MalformedPrivateKey)',
        'end if',
        'content: DerItem = wrapped[1]',
        'case part.tag is',
        'when 0',
        'curve: @List(Byte) = named_curve(private_octets, content)',
        'if not curve?',
        'return Result.Err(error = MalformedPrivateKey)',
        'end if',
        'if curve <> OID_SECP256R1',
        'return Result.Err(error = UnsupportedPrivateKey)',
        'end if',
        'when 1',
        'bits: @DerBits = bit_string(private_octets, content)',
        'if not bits? or bits.unused <> 0 or count(bits.octets) <> P256_POINT_OCTETS',
        'return Result.Err(error = MalformedPrivateKey)',
        'end if',
        'head: @Byte = get(bits.octets, 1)',
        'if not head? or head <> UNCOMPRESSED',
        'return Result.Err(error = MalformedPrivateKey)',
        'end if',
        'public_key = bits.octets',
        'when others',
        'return Result.Err(error = MalformedPrivateKey)',
        'end case',
        'next_tag = DerTagNumber(part.tag + 1)',
        'end for',
        'found: @List(Byte) = public_key',
        'return Result.Ok(value = PrivateKeyMaterial(kind = P256PrivateKey, secret = scalar, public_key = found))',
    ],
    (DER, "integer_octets"): [
        'ALL_ONES: Byte = 0xFF',
        'if not universal(item, TAG_INTEGER, FALSE)',
        'return NONE',
        'end if',
        'extracted: @List(Byte) = value_bytes(source, item)',
        'if not extracted? or count(extracted) == 0',
        'return NONE',
        'end if',
        'bytes: List(Byte) = extracted',
        'if count(bytes) > 1',
        'first: @Byte = get(bytes, 1)',
        'second: @Byte = get(bytes, 2)',
        'if not first? or not second? or (first == 0 and second < CONTINUATION_BIT) or',
        '(first == ALL_ONES and second >= CONTINUATION_BIT)',
        'return NONE',
        'end if',
        'end if',
        'return bytes',
    ],
    (DER, "bit_string"): [
        'if not universal(item, TAG_BIT_STRING, FALSE)',
        'return NONE',
        'end if',
        'extracted: @List(Byte) = value_bytes(source, item)',
        'if not extracted?',
        'return NONE',
        'end if',
        'bytes: List(Byte) = extracted',
        'first: @Byte = get(bytes, 1)',
        'if not first?',
        'return NONE',
        'end if',
        "unused: @UnusedBits = UnusedBits'try(first)",
        'if not unused?',
        'return NONE',
        'end if',
        'bits: List(Byte) = right(bytes, count(bytes) - 1)',
        'if count(bits) == 0',
        'if unused <> 0',
        'return NONE',
        'end if',
        'else',
        'mask: Byte = Byte(shift_left(Word64(1), unused) - 1)',
        'last: @Byte = get(bits, count(bits))',
        'if not last? or bit_and(last, mask) <> 0',
        'return NONE',
        'end if',
        'end if',
        'return DerBits(octets = bits, unused = unused)',
    ],
    (DER, "object_identifier"): [
        'if not universal(item, TAG_OID, FALSE)',
        'return NONE',
        'end if',
        'bytes: @List(Byte) = value_bytes(source, item)',
        'if not bytes? or count(bytes) == 0',
        'return NONE',
        'end if',
        'first_digit: Boolean = TRUE',
        'for octet in bytes',
        'if first_digit and octet == CONTINUATION_BIT',
        'return NONE',
        'end if',
        'first_digit = octet < CONTINUATION_BIT',
        'end for',
        'if first_digit',
        'return bytes',
        'end if',
        'return NONE',
    ],
}

NUMBER = r"(0x[0-9A-Fa-f_]+|[0-9_]+)"
BYTES = r"List\(Byte\) = List\(([0-9A-Fa-fx_, ]+)\)"
# (file, Lean constant, pattern whose group 1 is the source's number)
CONSTANTS = [
    (PKCS8, "PRIVATE_KEY_OCTETS", r"\n\s*PRIVATE_KEY_OCTETS = " + NUMBER + r"\n"),
    (PKCS8, "P256_POINT_OCTETS", r"\n\s*P256_POINT_OCTETS = " + NUMBER + r"\n"),
    (PKCS8, "KEY_FIELDS", r"\n\s*KEY_FIELDS = " + NUMBER + r"\n"),
    (PKCS8, "MAX_KEY_FIELDS", r"\n\s*MAX_KEY_FIELDS = " + NUMBER + r"\n"),
    (PKCS8, "ALGORITHM_FIELDS", r"\n\s*ALGORITHM_FIELDS = " + NUMBER + r"\n"),
    (PKCS8, "EC_KEY_FIELDS", r"\n\s*EC_KEY_FIELDS = " + NUMBER + r"\n"),
    (PKCS8, "MAX_EC_KEY_FIELDS", r"\n\s*MAX_EC_KEY_FIELDS = " + NUMBER + r"\n"),
    (PKCS8, "ATTRIBUTES_TAG", r"\n\s*ATTRIBUTES_TAG: DerTagNumber = " + NUMBER + r"\n"),
    (PKCS8, "EC_PARAMETERS_TAG", r"\n\s*EC_PARAMETERS_TAG: DerTagNumber = " + NUMBER + r"\n"),
    (PKCS8, "UNCOMPRESSED", r"\n\s*UNCOMPRESSED: Byte = " + NUMBER + r"\n"),
    (DER, "TAG_BIT_STRING", r"\n\s*TAG_BIT_STRING: DerTagNumber = " + NUMBER + r"\n"),
    (DER, "TAG_OCTET_STRING", r"\n\s*TAG_OCTET_STRING: DerTagNumber = " + NUMBER + r"\n"),
    (DER, "TAG_OID", r"\n\s*TAG_OID: DerTagNumber = " + NUMBER + r"\n"),
    (DER, "TAG_INTEGER", r"\n\s*TAG_INTEGER: DerTagNumber = " + NUMBER + r"\n"),
    (DER, "TAG_SEQUENCE", r"\n\s*TAG_SEQUENCE: DerTagNumber = " + NUMBER + r"\n"),
    (DER, "CONTINUATION_BIT", r"\n\s*CONTINUATION_BIT: Byte = " + NUMBER + r"\n"),
    (DER, "UNUSED_LAST", r"\n\s*type UnusedBits is 0\.\." + NUMBER + r"\n"),
    (DER, "ALL_ONES", r"\n\s*ALL_ONES: Byte = " + NUMBER + r"\n"),
]
# (file, Lean constant, pattern whose group 1 lists the octets)
BYTE_LISTS = [
    (PKCS8, "OID_EC_PUBLIC_KEY", r"\n\s*OID_EC_PUBLIC_KEY: " + BYTES + r"\n"),
    (PKCS8, "OID_SECP256R1", r"\n\s*OID_SECP256R1: " + BYTES + r"\n"),
    (PKCS8, "OID_ED25519", r"\n\s*OID_ED25519: " + BYTES + r"\n"),
    (PKCS8, "VERSION_ZERO", r"\n\s*VERSION_ZERO: " + BYTES + r"\n"),
    (PKCS8, "EC_KEY_VERSION", r"\n\s*EC_KEY_VERSION: " + BYTES + r"\n"),
]
NAMESPACE = {"TAG_INTEGER": "DerImpl.", "TAG_SEQUENCE": "DerImpl.", "CONTINUATION_BIT": "DerImpl."}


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
        facts.append(f"theorem {const}_src : {NAMESPACE.get(const, '')}{const} = {number(m.group(1))} := rfl")
    for path, const, pattern in BYTE_LISTS:
        m = re.search(pattern, texts[path])
        require(m, f"{const}: {pattern} not found in {path}")
        values = ", ".join(str(number(v.strip())) for v in m.group(1).split(","))
        facts.append(f"theorem {const}_src : {const} = [{values}] := rfl")
    listing = "\n".join(f"{name}:\n" + "\n".join(f"  {s}" for s in stmts) for name, stmts in got.items())
    constants = "\n".join(facts)
    return f"""import NetCrypto.Pkcs8Sound
/-! Generated by tools/check_pkcs8.py from net_pkcs8.brava and net_der.brava.
The statements below are pinned; NetCrypto/Pkcs8Impl.lean transcribes them.

{listing}
-/
namespace NetCrypto.Pkcs8Source
open NetCrypto.DerImpl NetCrypto.Pkcs8Impl NetCrypto.Pkcs8Spec

-- the constants, as the sources state them
{constants}

-- the pinned reader accepts exactly the profile's encodings
theorem read_pkcs8_src (der : List Nat) (octets : ∀ o ∈ der, o < 256) (m : Material) :
    readPkcs8 der = .ok m ↔ Accepted der m := Pkcs8Sound.readPkcs8_ok_iff der octets m

end NetCrypto.Pkcs8Source
"""


def main():
    root, proof = Path(sys.argv[1]), Path(sys.argv[2])
    texts = {p: (root / p).read_text(encoding="utf-8").replace("\r\n", "\n") for p in (PKCS8, DER)}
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
