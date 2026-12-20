"""Check NetRsa against NetCrypto/RsaImpl.lean.

The checker reads standard_source/NetRsa/net_rsa.brava, requires every
statement of rsa_public_key, public_operation, verify_pkcs1_sha256,
verify_pss_sha256, verify_encoded_pss, mgf1 and bit_length to be the pinned
one (RsaImpl transcribes them), checks the constants they use, translates
their arithmetic (the octet sizes, the discarded bits, the MGF1 counter
octets, the bit length, the DigestInfo prefix) into Lean, and writes
NetCrypto/RsaSource.lean stating that each translation is the model's
(`rfl`).

Usage (from lean/featherweight):
  python tools/check_rsa.py ../.. NetCrypto/RsaSource.lean [--compare]
"""
import re
import sys
from pathlib import Path

from check_p256_core import body, require, statements

RSA = "standard_source/NetRsa/net_rsa.brava"

PINNED = {
    "rsa_public_key": [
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
        "if count(exponent) > MAX_EXPONENT_OCTETS",
        "return NONE",
        "end if",
        "power: List(Byte) = exponent",
        "final_octet: @Byte = get(power, count(power))",
        "if not final_octet? or bit_and(final_octet, ONE) == 0 or",
        "(count(power) == 1 and final_octet < MIN_EXPONENT)",
        "return NONE",
        "end if",
        "modulus_octets: @RsaOctets = RsaOctets'try(count(modulus))",
        "if not modulus_octets?",
        "return NONE",
        "end if",
        "modulus_bits: RsaBits = bit_length(modulus, modulus_octets)",
        "if modulus_bits < MIN_RSA_BITS",
        "return NONE",
        "end if",
        "ring: @Montgomery = montgomery(modulus)",
        "if not ring?",
        "return NONE",
        "end if",
        "exponent_check: @List(ModWord) = from_bytes(ring, power)",
        "if not exponent_check?",
        "return NONE",
        "end if",
        "return RsaPublicKey(ring, power, modulus_octets, modulus_bits)",
    ],
    "public_operation": [
        "if count(signature) <> key.octets",
        "return NONE",
        "end if",
        "powered: @List(ModWord) = power_from_bytes(key.ring, signature, key.exponent)",
        "if not powered?",
        "return NONE",
        "end if",
        "return to_bytes(key.ring, powered, size)",
    ],
    "verify_pkcs1_sha256": [
        "hashed: Digest = sha_256(message)",
        "digest_info: List(Byte) = SHA256_DIGEST_INFO & hashed.bytes",
        "if key.octets < count(digest_info) + PKCS1_FRAMING_BYTES + PKCS1_MIN_PADDING",
        "return FALSE",
        "end if",
        "encoded: @List(Byte) = public_operation(key, signature, ElementCount(key.octets))",
        "if not encoded?",
        "return FALSE",
        "end if",
        "pad_octet: List(Byte) = List(PAD_BYTE)",
        "expected: List(Byte) = List(ZERO, ONE) & repeat(pad_octet, key.octets - count(digest_info) - "
        "PKCS1_FRAMING_BYTES) & List(ZERO) & digest_info",
        "return constant_time_equal(Digest(bytes = encoded), Digest(bytes = expected))",
    ],
    "verify_pss_sha256": [
        "em_bits: ElementCount = ElementCount(key.bits - 1)",
        "~size: ElementCount = ",
        "if size < SHA256_BYTES + PSS_SALT_BYTES + PSS_FRAMING_BYTES",
        "return FALSE",
        "end if",
        "encoded: @List(Byte) = public_operation(key, signature, size)",
        "if not encoded?",
        "return FALSE",
        "end if",
        "~discarded: Byte = ",
        "return verify_encoded_pss(encoded, message, discarded)",
    ],
    "verify_encoded_pss": [
        "size: ElementCount = count(encoded)",
        "if size < SHA256_BYTES + PSS_SALT_BYTES + PSS_FRAMING_BYTES or discarded >= OCTET_BITS",
        "return FALSE",
        "end if",
        "if encoded[size] <> PSS_TRAILER",
        "return FALSE",
        "end if",
        "body_size: ElementCount = ElementCount(size - SHA256_BYTES - 1)",
        "masked: List(Byte) = left(encoded, body_size)",
        "hash: List(Byte) = slice(encoded, body_size + 1..size - 1)",
        "mask: Byte = shift_right(PAD_BYTE, discarded)",
        "first: @Byte = get(masked, 1)",
        "if not first? or bit_and(first, mask) <> first",
        "return FALSE",
        "end if",
        "stream: List(Byte) = mgf1(hash, body_size)",
        "padding_size: ElementCount = ElementCount(body_size - PSS_SALT_BYTES - 1)",
        "mutable salt: List(Byte) = List()",
        "for i in 1..body_size",
        "encoded_octet: @Byte = get(masked, i)",
        "mask_octet: @Byte = get(stream, i)",
        "if not encoded_octet? or not mask_octet?",
        "return FALSE",
        "end if",
        "decoded: Byte = bit_xor(encoded_octet, mask_octet)",
        "if i == 1",
        "decoded = bit_and(decoded, mask)",
        "end if",
        "if i <= padding_size",
        "if decoded <> ZERO",
        "return FALSE",
        "end if",
        "elsif i == padding_size + 1",
        "if decoded <> ONE",
        "return FALSE",
        "end if",
        "else",
        "salt = append(salt, decoded)",
        "end if",
        "end for",
        "hashed: Digest = sha_256(message)",
        "decoded_salt: List(Byte) = salt",
        "zero: List(Byte) = List(ZERO)",
        "prefix: List(Byte) = repeat(zero, PSS_PREFIX_BYTES)",
        "expected: Digest = sha_256(prefix & hashed.bytes & decoded_salt)",
        "return constant_time_equal(expected, Digest(bytes = hash))",
    ],
    "mgf1": [
        "mutable mask: List(Byte) = List()",
        "~blocks: ElementCount = ",
        "for i in 0..blocks - 1",
        "counter: ModWord = ModWord(i)",
        "~octets: List(Byte) = ",
        "part: Digest = sha_256(seed & octets)",
        "mask = mask & part.bytes",
        "end for",
        "frozen: List(Byte) = mask",
        "return left(frozen, size)",
    ],
    "bit_length": [
        "first: @Byte = get(bytes, 1)",
        "high_bits: OctetBitCount = 1",
        "if first?",
        "for i in 2..OCTET_BITS",
        "if shift_right(first, i - 1) <> 0",
        "high_bits = OctetBitCount(i)",
        "end if",
        "end for",
        "end if",
        "~return ",
    ],
}

CONSTANTS = [
    r"\n\s*MAX_RSA_OCTETS = 1_024\n",
    r"\n\s*MIN_RSA_BITS = 2_048\n",
    r"\n\s*type RsaOctets is 1\.\.MAX_RSA_OCTETS\n",
    r"\n\s*type RsaBits is 1\.\.MAX_RSA_OCTETS \* OCTET_BITS\n",
    r"\n\s*type OctetBitCount is 1\.\.OCTET_BITS\n",
    r"\n\s*RSAPUBLICKEY_FIELDS = 2\n",
    r"\n\s*SHA256_BYTES = 32\n",
    r"\n\s*PKCS1_FRAMING_BYTES = 3\n",
    r"\n\s*PKCS1_MIN_PADDING = 8\n",
    r"\n\s*PSS_SALT_BYTES = SHA256_BYTES\n",
    r"\n\s*PSS_PREFIX_BYTES = 8\n",
    r"\n\s*PSS_FRAMING_BYTES = 2\n",
    r"\n\s*MIN_EXPONENT: Byte = 3\n",
    r"\n\s*MAX_EXPONENT_OCTETS = 4\n",
    r"\n\s*OCTET_BITS = 8\n",
    r"\n\s*OCTET_MASK: ModWord = 255\n",
    r"\n\s*ZERO: Byte = 0\n",
    r"\n\s*ONE: Byte = 1\n",
    r"\n\s*PAD_BYTE: Byte = 0xFF\n",
    r"\n\s*PSS_TRAILER: Byte = 0xBC\n",
]

NAMES = {"OCTET_BITS": "8", "SHA256_BYTES": "32", "OCTET_MASK": "255"}
TOKEN = re.compile(r"\s*(0x[0-9A-Fa-f_]+|[0-9_]+|[A-Za-z_][A-Za-z0-9_.]*|[-+*(),])")
CASTS = {"ElementCount", "Byte", "ModWord", "RsaBits"}
BINARY = {"Math.quotient": "({} / {})", "Math.remainder": "({} % {})", "bit_and": "({} &&& {})",
          "shift_right": "({} >>> {})"}


class Translate:
    def __init__(self, text, names):
        text, self.toks, pos = text.strip(), [], 0
        while pos < len(text):
            m = TOKEN.match(text, pos)
            require(m, f"cannot read {text[pos:]!r}")
            self.toks.append(m.group(1))
            pos = m.end()
        self.i, self.names = 0, dict(NAMES, **names)

    def take(self, want=None):
        tok = self.toks[self.i] if self.i < len(self.toks) else None
        require(tok is not None and (want is None or tok == want), f"expected {want}, got {tok}")
        self.i += 1
        return tok

    def peek(self):
        return self.toks[self.i] if self.i < len(self.toks) else None

    def run(self):
        term = self.sum()
        require(self.peek() is None, "trailing tokens")
        return term

    def sum(self):
        term = self.product()
        while self.peek() in ("+", "-"):
            op = self.take()
            term = f"({term} {op} {self.product()})"
        return term

    def product(self):
        term = self.atom()
        while self.peek() == "*":
            self.take()
            term = f"({term} * {self.atom()})"
        return term

    def atom(self):
        tok = self.take()
        if tok == "(":
            term = self.sum()
            self.take(")")
            return term
        if tok[0].isdigit():
            return str(int(tok.replace("_", ""), 0))
        if tok in CASTS:
            self.take("(")
            term = self.sum()
            self.take(")")
            return term
        if tok in BINARY:
            self.take("(")
            a = self.sum()
            self.take(",")
            b = self.sum()
            self.take(")")
            return BINARY[tok].format(a, b)
        if tok == "List":
            self.take("(")
            items = [self.sum()]
            while self.peek() == ",":
                self.take()
                items.append(self.sum())
            self.take(")")
            return "[" + ", ".join(items) + "]"
        require(tok in self.names, f"unmapped name {tok}")
        return self.names[tok]


def joined(text):
    """statements(), with a line ending in an operator continued on the next."""
    out = []
    for stmt in statements(text):
        if out and (out[-1].endswith(("&", " or", " and", ","))):
            out[-1] += " " + stmt
        else:
            out.append(stmt)
    return out


def check(have, want, name):
    ok = len(have) == len(want) and all(
        h.startswith(w[1:]) if w.startswith("~") else h == w for h, w in zip(have, want))
    require(ok, f"{name}: statements differ from the pinned list:\n" + "\n".join(f"  {h!r}" for h in have))


def generate(source):
    for pattern in CONSTANTS:
        require(re.search(pattern, source), f"constant {pattern} not found")
    got = {}
    for name, want in PINNED.items():
        have = statements(body(source, name))
        check(have, want, name)
        got[name] = have
    m = re.search(r"\n\s*SHA256_DIGEST_INFO: List\(Byte\) = (List\([^)]*\))\n", source)
    require(m, "SHA256_DIGEST_INFO not found")
    info = Translate(" ".join(m.group(1).split()), {}).run()
    pss = got["verify_pss_sha256"]
    size = Translate(pss[1].split(" = ", 1)[1], {"em_bits": "emBits"}).run()
    disc = Translate(pss[9].split(" = ", 1)[1], {"em_bits": "emBits"}).run()
    mg = got["mgf1"]
    blocks = Translate(mg[1].split(" = ", 1)[1], {"size": "size"}).run()
    octs = Translate(mg[4].split(" = ", 1)[1], {"counter": "i"}).run()
    bl = Translate(got["bit_length"][9][len("return "):], {"octets": "octets", "high_bits": "high"}).run()
    return f"""import NetCrypto.RsaProof
/-! Generated by tools/check_rsa.py from net_rsa.brava. The statements of
rsa_public_key, public_operation, verify_pkcs1_sha256, verify_pss_sha256,
verify_encoded_pss, mgf1 and bit_length are pinned; their arithmetic,
translated here, is the model's (NetCrypto/RsaImpl.lean). -/
namespace NetCrypto.RsaSource
open NetCrypto.RsaImpl

theorem digest_info_src : SHA256_DIGEST_INFO = {info} := rfl
-- verify_pss_sha256: size and discarded from em_bits = key.bits - 1
theorem pss_size_src (emBits : Nat) : pssSize emBits = {size} := rfl
theorem pss_discarded_src (emBits : Nat) : pssDiscarded emBits = {disc} := rfl
-- mgf1: the number of blocks and the four counter octets
theorem mgf1_blocks_src (size : Nat) : mgf1Blocks size = {blocks} := rfl
theorem mgf1_counter_src (i : Nat) : counterOctets i = {octs} := rfl
-- bit_length: the returned value
theorem bit_length_src (octets high : Nat) : bitCount octets high = {bl} := rfl

end NetCrypto.RsaSource
"""


def main():
    root, proof = Path(sys.argv[1]), Path(sys.argv[2])
    text = generate((root / RSA).read_text(encoding="utf-8").replace("\r\n", "\n"))
    if "--compare" in sys.argv[3:]:
        have = proof.read_text(encoding="utf-8").replace("\r\n", "\n")
        require(have == text, f"{proof} differs from the text the sources generate")
        print(f"{proof} matches the sources")
        return
    proof.write_text(text, encoding="utf-8", newline="\n")
    print(f"wrote {proof}")


if __name__ == "__main__":
    main()
