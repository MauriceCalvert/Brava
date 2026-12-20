"""Check NetDer (and the DER prefix of its two TLS callers) against NetCrypto/DerImpl.lean.

The checker reads standard_source/NetDer/net_der.brava and requires every
statement of read_der, read_item, read_identifier, read_tag_class,
read_length, children, bounded_children, universal, value_bytes and
unsigned_integer to be the pinned one (DerImpl transcribes them). The
statements carrying arithmetic (the class code, the next tag number, the
next length, the constructed flag) are pinned up to that arithmetic, which
is translated into Lean. It also requires the DER prefix of rsa_public_key
(standard_source/NetRsa/net_rsa.brava) and verify_ecdsa_sha256
(standard_source/NetP256/net_p256.brava) to be the pinned statements that
`DerImpl.derPair` transcribes, and reads the constants these use (NetDer's,
RSAPUBLICKEY_FIELDS, ECDSA_COMPONENTS, the ranges of DerCursor,
DerTagNumber and Collections' ElementCount, and the Core named number
MAX_LENGTH of docs/spec/17_library.md). It writes NetCrypto/DerSource.lean,
which states that each constant and each translation is the model's
(`rfl`).

Usage (from lean/featherweight):
  python tools/check_der.py ../.. NetCrypto/DerSource.lean [--compare]
"""
import re
import sys
from pathlib import Path

from check_p256_core import body, require, statements
from check_rsa import Translate, check

DER = "standard_source/NetDer/net_der.brava"
RSA = "standard_source/NetRsa/net_rsa.brava"
P256 = "standard_source/NetP256/net_p256.brava"
LIST = "standard_source/Collections/collections_list.brava"
LIBRARY = "docs/spec/17_library.md"

PINNED = {
    "read_der": [
        "bound: DerCursor = DerCursor(count(bytes) + 1)",
        "item: @DerItem = read_item(bytes, DerCursor'first, bound)",
        "if item? and item.after == bound",
        "return item",
        "end if",
        "return NONE",
    ],
    "read_item": [
        "if first >= limit or limit > count(bytes) + 1",
        "return NONE",
        "end if",
        "initial: Byte = bytes[first]",
        "following: DerCursor = DerCursor(first + 1)",
        "tail: @Identifier = read_identifier(bytes, initial, following, limit)",
        "if not tail?",
        "return NONE",
        "end if",
        "if tail.kind == UniversalTag and tail.tag == EOC_TAG",
        "return NONE",
        "end if",
        "size: @LengthField = read_length(bytes, tail.after, limit)",
        "if not size?",
        "return NONE",
        "end if",
        "if size.length > limit - size.after",
        "return NONE",
        "end if",
        "reached: @DerCursor = DerCursor'try(size.after + size.length)",
        "if not reached?",
        "return NONE",
        "end if",
        "~return DerItem(kind = tail.kind, tag = tail.tag, constructed = ",
    ],
    "children": [
        "return bounded_children(bytes, parent, MAX_LENGTH)",
    ],
    "bounded_children": [
        "if not parent.constructed or parent.content > parent.after or parent.after > count(bytes) + 1",
        "return NONE",
        "end if",
        "scratch: DerCursor = parent.content",
        "mutable items: List(DerItem) = List()",
        "while scratch < parent.after",
        "if count(items) >= limit",
        "return NONE",
        "end if",
        "item: @DerItem = read_item(bytes, scratch, parent.after)",
        "if not item?",
        "return NONE",
        "end if",
        "items = append(items, item)",
        "scratch = item.after",
        "end while",
        "result: List(DerItem) = items",
        "return result",
    ],
    "universal": [
        "return item.kind == UniversalTag and item.tag == tag and item.constructed == constructed",
    ],
    "value_bytes": [
        "if item.content > item.after or item.after > count(source) + 1",
        "return NONE",
        "end if",
        "if item.content == item.after",
        "empty: List(Byte) = List()",
        "return empty",
        "end if",
        "return slice(source, item.content..item.after - 1)",
    ],
    "unsigned_integer": [
        "if not universal(item, TAG_INTEGER, FALSE)",
        "return NONE",
        "end if",
        "extracted: @List(Byte) = value_bytes(source, item)",
        "if not extracted?",
        "return NONE",
        "end if",
        "bytes: List(Byte) = extracted",
        "first: @Byte = get(bytes, 1)",
        "if not first? or first >= CONTINUATION_BIT",
        "return NONE",
        "end if",
        "if first == 0 and count(bytes) > 1",
        "second: @Byte = get(bytes, 2)",
        "if not second? or second < CONTINUATION_BIT",
        "return NONE",
        "end if",
        "return right(bytes, count(bytes) - 1)",
        "end if",
        "return bytes",
    ],
    "read_identifier": [
        "kind: DerClass = read_tag_class(initial)",
        "part: Byte = bit_and(initial, LOW_TAG_MASK)",
        "if part <> HIGH_TAG_FORM",
        "return Identifier(kind = kind, tag = DerTagNumber(part), after = start)",
        "end if",
        "head: @Byte = get(bytes, start)",
        "if start >= limit or not head? or bit_and(head, LOW_SEVEN_MASK) == 0",
        "return NONE",
        "end if",
        "tag: DerTagNumber = 0",
        "cursor: DerCursor = start",
        "while cursor < limit",
        "octet: @Byte = get(bytes, cursor)",
        "if not octet?",
        "return NONE",
        "end if",
        "~next: @DerTagNumber = DerTagNumber'try(",
        "if not next?",
        "return NONE",
        "end if",
        "tag = next",
        "cursor = DerCursor(cursor + 1)",
        "if octet < CONTINUATION_BIT",
        "if tag < HIGH_TAG_FORM",
        "return NONE",
        "end if",
        "return Identifier(kind = kind, tag = tag, after = cursor)",
        "end if",
        "end while",
        "return NONE",
    ],
    "read_tag_class": [
        "~type_code: Byte = ",
        "case type_code is",
        "when 0",
        "return UniversalTag",
        "when 1",
        "return ApplicationTag",
        "when 2",
        "return ContextTag",
        "when others",
        "return PrivateTag",
        "end case",
    ],
    "read_length": [
        "if start >= limit",
        "return NONE",
        "end if",
        "initial: @Byte = get(bytes, start)",
        "if not initial?",
        "return NONE",
        "end if",
        "cursor: DerCursor = DerCursor(start + 1)",
        "if initial < SHORT_LENGTH_LIMIT",
        "return LengthField(length = ElementCount(initial), after = cursor)",
        "end if",
        "width: Byte = bit_and(initial, LOW_SEVEN_MASK)",
        "if width == 0 or width > LONG_LENGTH_MAX_OCTETS or width > limit - cursor",
        "return NONE",
        "end if",
        "length: ElementCount = 0",
        "for _ in 1..width",
        "if cursor >= limit",
        "return NONE",
        "end if",
        "octet: @Byte = get(bytes, cursor)",
        "if not octet? or (cursor == start + 1 and octet == 0)",
        "return NONE",
        "end if",
        "~next: @ElementCount = ElementCount'try(",
        "if not next?",
        "return NONE",
        "end if",
        "length = next",
        "cursor = DerCursor(cursor + 1)",
        "end for",
        "if length < SHORT_LENGTH_LIMIT",
        "return NONE",
        "end if",
        "return LengthField(length = length, after = cursor)",
    ],
}

# The DER prefix of the callers (`DerImpl.derPair`); the rest of each body is
# pinned by tools/check_rsa.py and tools/check_p256_protocol.py.
CALLERS = {
    (RSA, "rsa_public_key"): [
        "top: @DerItem = read_der(encoded)",
        "if not top? or not universal(top, TAG_SEQUENCE, TRUE)",
        "return NONE",
        "end if",
        "fields: @List(DerItem) = children(encoded, top)",
        "if not fields?",
        "return NONE",
        "end if",
        "members: List(DerItem) = fields",
        "if count(members) <> RSAPUBLICKEY_FIELDS",
        "return NONE",
        "end if",
        "modulus: @List(Byte) = unsigned_integer(encoded, members[1])",
        "exponent: @List(Byte) = unsigned_integer(encoded, members[RSAPUBLICKEY_FIELDS])",
        "if not modulus? or not exponent? or count(exponent) == 0 or count(modulus) == 0",
        "return NONE",
        "end if",
    ],
    (P256, "verify_ecdsa_sha256"): [
        "signer: @JacobianPoint = public_key_point(domain, peer)",
        "top: @DerItem = read_der(signature)",
        "if not signer? or not top? or not universal(top, TAG_SEQUENCE, TRUE)",
        "return FALSE",
        "end if",
        "found_parts: @List(DerItem) = children(signature, top)",
        "if not found_parts?",
        "return FALSE",
        "end if",
        "parts: List(DerItem) = found_parts",
        "if count(parts) <> ECDSA_COMPONENTS",
        "return FALSE",
        "end if",
        "raw_r: @List(Byte) = unsigned_integer(signature, parts[1])",
        "raw_s: @List(Byte) = unsigned_integer(signature, parts[ECDSA_COMPONENTS])",
        "if not raw_r? or not raw_s?",
        "return FALSE",
        "end if",
    ],
}

NUMBER = r"(0x[0-9A-Fa-f_]+|[0-9_]+)"
# (file, Lean constant, pattern whose group 1 is the source's value)
CONSTANTS = [
    (DER, "TAG_INTEGER", r"\n\s*TAG_INTEGER: DerTagNumber = " + NUMBER + r"\n"),
    (DER, "TAG_SEQUENCE", r"\n\s*TAG_SEQUENCE: DerTagNumber = " + NUMBER + r"\n"),
    (DER, "CLASS_SHIFT", r"\n\s*CLASS_SHIFT = " + NUMBER + r"\n"),
    (DER, "CONSTRUCTED_BIT", r"\n\s*CONSTRUCTED_BIT: Byte = " + NUMBER + r"\n"),
    (DER, "LOW_TAG_MASK", r"\n\s*LOW_TAG_MASK: Byte = " + NUMBER + r"\n"),
    (DER, "CONTINUATION_BIT", r"\n\s*CONTINUATION_BIT: Byte = " + NUMBER + r"\n"),
    (DER, "LOW_SEVEN_MASK", r"\n\s*LOW_SEVEN_MASK: Byte = " + NUMBER + r"\n"),
    (DER, "EOC_TAG", r"\n\s*EOC_TAG: DerTagNumber = " + NUMBER + r"\n"),
    (DER, "SHORT_LENGTH_LIMIT", r"\n\s*SHORT_LENGTH_LIMIT = " + NUMBER + r"\n"),
    (DER, "LENGTH_RADIX", r"\n\s*LENGTH_RADIX = " + NUMBER + r"\n"),
    (DER, "LONG_LENGTH_MAX_OCTETS", r"\n\s*LONG_LENGTH_MAX_OCTETS = " + NUMBER + r"\n"),
    (DER, "TAG_RADIX", r"\n\s*TAG_RADIX = " + NUMBER + r"\n"),
    (DER, "TAG_NUMBER_LAST", r"\n\s*type DerTagNumber is 0\.\." + NUMBER + r"\n"),
    (RSA, "FIELDS", r"\n\s*RSAPUBLICKEY_FIELDS = " + NUMBER + r"\n"),
    (P256, "FIELDS", r"\n\s*ECDSA_COMPONENTS = " + NUMBER + r"\n"),
]
# (file, Lean constant, pattern whose group 1 is an expression, names)
RANGES = [
    (DER, "HIGH_TAG_FORM", r"\n\s*HIGH_TAG_FORM: Byte = ([A-Z_]+)\n"),
    (DER, "CURSOR_LAST", r"\n\s*type DerCursor is 1\.\.([A-Z_0-9 +]+)\n"),
    (LIST, "ELEMENT_COUNT_LAST", r"\n\s*type ElementCount is 0\.\.([A-Z_0-9 +]+)\n"),
]
LIBRARY_MAX = r"`MAX_LENGTH = 2 \*\* ([0-9]+)`"
DER_NAMES = {n: n for n in ["CLASS_SHIFT", "CONSTRUCTED_BIT", "LOW_TAG_MASK", "CONTINUATION_BIT", "LOW_SEVEN_MASK",
                            "LENGTH_RADIX", "TAG_RADIX", "MAX_LENGTH"]}


def caller_prefix(source, name, want):
    have = statements(body(source, name))
    require(have[:len(want)] == want, f"{name}: the DER prefix differs from the pinned list:\n"
            + "\n".join(f"  {h!r}" for h in have[:len(want)]))


def wrapped(stmt, prefix):
    """The argument of the `T'try(...)` that ends `stmt`."""
    require(stmt.endswith(")"), f"{stmt!r} does not end in ')'")
    return stmt[len(prefix):-1]


def generate(texts):
    der = texts[DER]
    got = {}
    for name, want in PINNED.items():
        have = statements(body(der, name))
        check(have, want, name)
        got[name] = have
    for (path, name), want in CALLERS.items():
        caller_prefix(texts[path], name, want)
    facts = []
    for path, const, pattern in CONSTANTS:
        m = re.search(pattern, texts[path])
        require(m, f"{const}: {pattern} not found in {path}")
        facts.append(f"theorem {const}_{len(facts)}_src : {const} = {int(m.group(1).replace('_', ''), 0)} := rfl")
    for path, const, pattern in RANGES:
        m = re.search(pattern, texts[path])
        require(m, f"{const}: {pattern} not found in {path}")
        facts.append(f"theorem {const}_{len(facts)}_src : {const} = {Translate(m.group(1), DER_NAMES).run()} := rfl")
    m = re.search(LIBRARY_MAX, texts[LIBRARY])
    require(m, "MAX_LENGTH not found in docs/spec/17_library.md")
    facts.append(f"theorem MAX_LENGTH_src : MAX_LENGTH = 2 ^ {int(m.group(1))} := rfl")

    tag_class = Translate(got["read_tag_class"][0][len("type_code: Byte = "):], dict(DER_NAMES, octet="octet")).run()
    ident = got["read_identifier"][16]
    tag_next = Translate(wrapped(ident, "next: @DerTagNumber = DerTagNumber'try("),
                         dict(DER_NAMES, tag="tag", octet="octet")).run()
    length = got["read_length"][24]
    length_next = Translate(wrapped(length, "next: @ElementCount = ElementCount'try("),
                            dict(DER_NAMES, length="length", octet="octet")).run()
    item = got["read_item"][-1]
    m = re.fullmatch(r"return DerItem\(kind = tail\.kind, tag = tail\.tag, constructed = (.*) <> 0, "
                     r"first = first, content = size\.after, after = reached\)", item)
    require(m, f"read_item: unexpected return {item!r}")
    constructed = Translate(m.group(1), dict(DER_NAMES, initial="initial")).run()

    listing = "\n".join(f"{name}:\n" + "\n".join(f"  {s}" for s in stmts) for name, stmts in got.items())
    callers = "\n".join(f"{name} (prefix):\n" + "\n".join(f"  {s}" for s in stmts)
                        for (_, name), stmts in CALLERS.items())
    constants = "\n".join(facts)
    return f"""import NetCrypto.DerImpl
/-! Generated by tools/check_der.py from net_der.brava, net_rsa.brava,
net_p256.brava, collections_list.brava and docs/spec/17_library.md. The
statements below are pinned (a `~` line up to its arithmetic, translated
here); NetCrypto/DerImpl.lean transcribes them, `derPair` the callers'
DER prefix.

{listing}
{callers}
-/
namespace NetCrypto.DerSource
open NetCrypto.DerImpl

-- the constants, as the sources state them
{constants}
-- read_tag_class: the class code
theorem type_code_src (octet : Nat) : typeCode octet = {tag_class} := rfl
-- read_identifier: the next tag number
theorem tag_next_src (tag octet : Nat) : tagNext tag octet = {tag_next} := rfl
-- read_length: the next length
theorem length_next_src (length octet : Nat) : lengthNext length octet = {length_next} := rfl
-- read_item: the constructed flag
theorem constructed_src (initial : Nat) : constructedOf initial = decide ({constructed} ≠ 0) := rfl

end NetCrypto.DerSource
"""


def main():
    root, proof = Path(sys.argv[1]), Path(sys.argv[2])
    texts = {p: (root / p).read_text(encoding="utf-8").replace("\r\n", "\n") for p in (DER, RSA, P256, LIST, LIBRARY)}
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
