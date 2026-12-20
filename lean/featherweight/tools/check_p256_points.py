"""Pin NetP256's point functions and ECDSA verification to the word-level Lean models.

NetCrypto/P256PointsImpl.lean transcribes, over Montgomery residues
(List Nat limbs), the NetP256 functions double_point, add_points,
choose_point, scalar_multiply, affine, square, twice, zero_mask,
public_key_point, p256_domain and verify_ecdsa_sha256, the NetMontgomery
functions they call (residue_add, residue_subtract, residue_select,
select_words, residue_one, residue_zero, fit_words, limb_at, multiply,
residue_power, power_words, from_bytes, from_bytes_reduced, to_bytes,
zero_words, low_word) and Hash's sha_256 wrapper.

This checker

* requires the signature and every statement of each of these functions,
  the JacobianPoint and AffinePoint groups and the P256Domain constructor
  to be exactly the pinned text the models were written from;
* translates the residue declarations of double_point and add_points into
  word-level Lean terms and states that the translations are
  `doublePoint` and `addPoints` (`rfl`);
* reads the constants the models use (P256_SCALAR_BYTES, ECDSA_COMPONENTS,
  UNCOMPRESSED, SEC1_BYTES, OCTET_BITS, ONE_OCTET, the curve octet lists,
  PRIME_MINUS_TWO, ORDER_MINUS_TWO; NetMontgomery's LIMB_MASK and its
  inputs) and states that each is the model's constant (`rfl`).

It writes NetCrypto/P256PointsSource.lean; `--compare` checks that the file
is the one the sources generate. A change to a pinned statement fails the
checker; a change to a translated expression or a constant fails the
generated Lean file.

Usage (from lean/featherweight):
  python tools/check_p256_points.py ../.. NetCrypto/P256PointsSource.lean [--compare]
"""
import re
import sys
from pathlib import Path

from check_p256_core import body, require, statements, tokenize

P256 = "standard_source/NetP256/net_p256.brava"
MONTGOMERY = "standard_source/NetMontgomery/net_montgomery.brava"
HASH = "standard_source/Hash/hash.brava"

# Signatures: the text from `function name(` to the ` is` that opens the body.
SIGNATURES = {
    P256: {
        "p256_domain": "function p256_domain() return @P256Domain require none ensure none is",
        "verify_ecdsa_sha256": "function verify_ecdsa_sha256(domain: P256Domain, peer: List(Byte), message: List(Byte), "
                               "signature: List(Byte)) return Boolean require none ensure none is",
        "public_key_point": "function public_key_point(domain: P256Domain, peer: List(Byte)) return @JacobianPoint "
                            "require none ensure none is",
        "affine": "function affine(ring: Montgomery, point: JacobianPoint) return @AffinePoint require none ensure none is",
        "scalar_multiply": "function scalar_multiply(ring: Montgomery, base: JacobianPoint, scalar: List(Byte)) "
                           "return JacobianPoint require none ensure none is",
        "double_point": "function double_point(ring: Montgomery, point: JacobianPoint) return JacobianPoint "
                        "require none ensure none is",
        "add_points": "function add_points(ring: Montgomery, left: JacobianPoint, right: JacobianPoint) "
                      "return JacobianPoint require none ensure none is",
        "square": "function square(ring: Montgomery, value: List(ModWord)) return List(ModWord) require none ensure none is",
        "twice": "function twice(ring: Montgomery, value: List(ModWord)) return List(ModWord) require none ensure none is",
        "zero_mask": "function zero_mask(value: List(ModWord)) return CarryBit require none ensure none is",
        "choose_point": "function choose_point(ring: Montgomery, left: JacobianPoint, right: JacobianPoint, "
                        "flag: CarryBit) return JacobianPoint require none ensure none is",
    },
    MONTGOMERY: {
        "from_bytes": "function from_bytes(ring: Montgomery, value: List(Byte)) return @List(ModWord) "
                      "require none ensure none is",
        "from_bytes_reduced": "function from_bytes_reduced(ring: Montgomery, value: List(Byte)) "
                              "return @List(ModWord) require none ensure none is",
        "to_bytes": "function to_bytes(ring: Montgomery, value: List(ModWord), size: Integral) return @List(Byte) "
                    "require none ensure none is",
        "residue_one": "function residue_one(ring: Montgomery) return List(ModWord) "
                       "require none ensure count(residue_one'result) == ring.width is",
        "residue_zero": "function residue_zero(ring: Montgomery) return List(ModWord) "
                        "require none ensure count(residue_zero'result) == ring.width is",
        "residue_add": "function residue_add(ring: Montgomery, left: List(ModWord), right: List(ModWord)) "
                       "return List(ModWord) require none ensure count(residue_add'result) == ring.width is",
        "residue_subtract": "function residue_subtract(ring: Montgomery, left: List(ModWord), right: List(ModWord)) "
                            "return List(ModWord) require none ensure count(residue_subtract'result) == ring.width is",
        "multiply": "function multiply(ring: Montgomery, lhs: List(ModWord), rhs: List(ModWord)) "
                    "return List(ModWord) require none ensure count(multiply'result) == ring.width is",
        "residue_select": "function residue_select(ring: Montgomery, left: List(ModWord), right: List(ModWord), "
                          "flag: CarryBit) return List(ModWord) require none "
                          "ensure count(residue_select'result) == ring.width is",
        "residue_power": "function residue_power(ring: Montgomery, base: List(ModWord), exponent: List(Byte)) "
                         "return List(ModWord) require none ensure count(residue_power'result) == ring.width is",
        "power_words": "function power_words(ring: Montgomery, base: List(ModWord), exponent: List(Byte)) "
                       "return List(ModWord) require none ensure count(power_words'result) == ring.width is",
        "select_words": "function select_words(left: List(ModWord), right: List(ModWord), width: WordCount, "
                        "flag: CarryBit) return List(ModWord) require none "
                        "ensure count(select_words'result) == width is",
        "zero_words": "function zero_words(size: WordCount) return List(ModWord) "
                      "require none ensure count(zero_words'result) == size is",
        "fit_words": "function fit_words(words: List(ModWord), width: WordCount) return List(ModWord) "
                     "require none ensure count(fit_words'result) == width is",
        "limb_at": "function limb_at(words: List(ModWord), index: ElementCount) return ModWord "
                   "require none ensure none is",
        "low_word": "function low_word(value: Word64) return ModWord require none ensure none is",
    },
    HASH: {
        "sha_256": "function sha_256(data: List(Byte)) return Digest require none ensure none is",
    },
}

PINNED = {P256: {}, MONTGOMERY: {}, HASH: {}}

PINNED[P256]["p256_domain"] = [
    "field: @Montgomery = montgomery(PRIME)",
    "order: @Montgomery = montgomery(ORDER)",
    "if not field? or not order?",
    "return NONE",
    "end if",
    "coefficient: @List(ModWord) = from_bytes(field, CURVE_B)",
    "base_x: @List(ModWord) = from_bytes(field, BASE_X)",
    "base_y: @List(ModWord) = from_bytes(field, BASE_Y)",
    "if not coefficient? or not base_x? or not base_y?",
    "return NONE",
    "end if",
    "base: JacobianPoint = JacobianPoint(x_coordinate = base_x, y_coordinate = base_y, z_coordinate = residue_one(field))",
    "return P256Domain(field, order, coefficient, base)",
]
PINNED[P256]["verify_ecdsa_sha256"] = [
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
    "component_r: @List(ModWord) = from_bytes(domain.order, raw_r)",
    "component_s: @List(ModWord) = from_bytes(domain.order, raw_s)",
    "if not component_r? or not component_s? or zero_mask(component_r) == 1 or zero_mask(component_s) == 1",
    "return FALSE",
    "end if",
    "hashed: Digest = sha_256(message)",
    "digest: @List(ModWord) = from_bytes_reduced(domain.order, hashed.bytes)",
    "if not digest?",
    "return FALSE",
    "end if",
    "inverse: List(ModWord) = residue_power(domain.order, component_s, ORDER_MINUS_TWO)",
    "u_first: @List(Byte) = to_bytes(domain.order, multiply(domain.order, digest, inverse), P256_SCALAR_BYTES)",
    "u_second: @List(Byte) = to_bytes(domain.order, multiply(domain.order, component_r, inverse), P256_SCALAR_BYTES)",
    "if not u_first? or not u_second?",
    "return FALSE",
    "end if",
    "first: JacobianPoint = scalar_multiply(domain.field, domain.base, u_first)",
    "second: JacobianPoint = scalar_multiply(domain.field, signer, u_second)",
    "sum: @AffinePoint = affine(domain.field, add_points(domain.field, first, second))",
    "if not sum?",
    "return FALSE",
    "end if",
    "coordinate: @List(ModWord) = from_bytes_reduced(domain.order, sum.x_coordinate)",
    "return coordinate? and coordinate == component_r",
]
PINNED[P256]["public_key_point"] = [
    "if count(peer) <> SEC1_BYTES or peer[1] <> UNCOMPRESSED",
    "return NONE",
    "end if",
    "coordinate_x: @List(ModWord) = from_bytes(domain.field, slice(peer, 2..P256_SCALAR_BYTES + 1))",
    "coordinate_y: @List(ModWord) = from_bytes(domain.field, right(peer, P256_SCALAR_BYTES))",
    "if not coordinate_x? or not coordinate_y?",
    "return NONE",
    "end if",
    "xx: List(ModWord) = square(domain.field, coordinate_x)",
    "xxx: List(ModWord) = multiply(domain.field, coordinate_x, xx)",
    "tripled: List(ModWord) = residue_add(domain.field, twice(domain.field, coordinate_x), coordinate_x)",
    "on_curve: List(ModWord) = residue_add(domain.field, residue_subtract(domain.field, xxx, tripled), domain.curve_b)",
    "if square(domain.field, coordinate_y) <> on_curve",
    "return NONE",
    "end if",
    "return JacobianPoint(x_coordinate = coordinate_x, y_coordinate = coordinate_y, z_coordinate = residue_one(domain.field))",
]
PINNED[P256]["affine"] = [
    "if zero_mask(point.z_coordinate) == 1",
    "return NONE",
    "end if",
    "inverse: List(ModWord) = residue_power(ring, point.z_coordinate, PRIME_MINUS_TWO)",
    "squared: List(ModWord) = square(ring, inverse)",
    "coordinate_x: @List(Byte) = to_bytes(ring, multiply(ring, point.x_coordinate, squared), P256_SCALAR_BYTES)",
    "coordinate_y: @List(Byte) = to_bytes(ring, multiply(ring, point.y_coordinate, multiply(ring, squared, inverse)), "
    "P256_SCALAR_BYTES)",
    "if coordinate_x? and coordinate_y?",
    "return AffinePoint(x_coordinate = coordinate_x, y_coordinate = coordinate_y)",
    "end if",
    "return NONE",
]
PINNED[P256]["scalar_multiply"] = [
    "zero: List(ModWord) = residue_zero(ring)",
    "one: List(ModWord) = residue_one(ring)",
    "result: JacobianPoint = JacobianPoint(x_coordinate = one, y_coordinate = one, z_coordinate = zero)",
    "for octet in scalar",
    "for i in 0..OCTET_BITS - 1",
    "bit: CarryBit = CarryBit(bit_and(shift_right(octet, OCTET_BITS - 1 - i), ONE_OCTET))",
    "doubled: JacobianPoint = double_point(ring, result)",
    "added: JacobianPoint = add_points(ring, doubled, base)",
    "result = choose_point(ring, doubled, added, bit)",
    "end for",
    "end for",
    "return result",
]
PINNED[P256]["square"] = ["return multiply(ring, value, value)"]
PINNED[P256]["twice"] = ["return residue_add(ring, value, value)"]
PINNED[P256]["zero_mask"] = [
    "aggregate: ModWord = 0",
    "for word in value",
    "aggregate = bit_or(aggregate, word)",
    "end for",
    "inverted: Word64 = Word64(WORD_RADIX - aggregate)",
    "return CarryBit(shift_right(inverted, WORD_BITS))",
]
PINNED[P256]["choose_point"] = [
    "return JacobianPoint(x_coordinate = residue_select(ring, left.x_coordinate, right.x_coordinate, flag), "
    "y_coordinate = residue_select(ring, left.y_coordinate, right.y_coordinate, flag), "
    "z_coordinate = residue_select(ring, left.z_coordinate, right.z_coordinate, flag))",
]
# double_point and add_points: every statement is translated or pinned below.
ADD_TAIL = [
    "ordinary: JacobianPoint = JacobianPoint(x_coordinate = next_x, y_coordinate = next_y, z_coordinate = next_z)",
    "equal: CarryBit = bit_and(zero_mask(difference), zero_mask(rise))",
    "combined: JacobianPoint = choose_point(ring, ordinary, double_point(ring, left), equal)",
    "combined = choose_point(ring, combined, left, zero_mask(right.z_coordinate))",
    "return choose_point(ring, combined, right, zero_mask(left.z_coordinate))",
]
DOUBLE_TAIL = ["return JacobianPoint(x_coordinate = next_x, y_coordinate = next_y, z_coordinate = next_z)"]

PINNED[MONTGOMERY]["from_bytes"] = [
    "if count(value) > ring.width * LIMB_BYTES",
    "return NONE",
    "end if",
    "words: List(ModWord) = decode_words(value, ring.width)",
    "mutable borrow: CarryBit = 0",
    "_ = subtract_words(words, ring.modulus, ring.width, mutable borrow)",
    "if borrow == 0",
    "return NONE",
    "end if",
    "return multiply_words(ring, words, ring.squared_radix, ring.width)",
]
PINNED[MONTGOMERY]["from_bytes_reduced"] = [
    "if count(value) > ring.width * LIMB_BYTES",
    "return NONE",
    "end if",
    "words: List(ModWord) = reduce(decode_words(value, ring.width), ring.modulus, 0, ring.width)",
    "mutable borrow: CarryBit = 0",
    "_ = subtract_words(words, ring.modulus, ring.width, mutable borrow)",
    "if borrow == 0",
    "return NONE",
    "end if",
    "return multiply_words(ring, words, ring.squared_radix, ring.width)",
]
PINNED[MONTGOMERY]["to_bytes"] = [
    "if count(value) <> ring.width or size < 0 or size > ring.width * LIMB_BYTES",
    "return NONE",
    "end if",
    "words: List(ModWord) = multiply_words(ring, value, ring.raw_one, ring.width)",
    "mutable little: List(Byte) = List()",
    "for word in words",
    "for i in 0..LIMB_BYTES - 1",
    "little = append(little, Byte(bit_and(shift_right(word, i * OCTET_BITS), OCTET_MASK)))",
    "end for",
    "end for",
    "padded: List(Byte) = little",
    "mutable ordered: List(Byte) = List()",
    "mutable excess: Byte = 0",
    "for i in 0..count(padded) - 1",
    "found: @Byte = get(padded, count(padded) - i)",
    "if not found?",
    "return NONE",
    "end if",
    "octet: Byte = found",
    "if i >= count(padded) - size",
    "ordered = append(ordered, octet)",
    "else",
    "excess = bit_or(excess, octet)",
    "end if",
    "end for",
    "if excess <> 0",
    "return NONE",
    "end if",
    "frozen: List(Byte) = ordered",
    "return frozen",
]
PINNED[MONTGOMERY]["residue_one"] = ["width: WordCount = ring.width", "return fit_words(ring.one, width)"]
PINNED[MONTGOMERY]["residue_zero"] = ["width: WordCount = ring.width", "return zero_words(width)"]
PINNED[MONTGOMERY]["residue_add"] = ["width: WordCount = ring.width", "return add_mod(left, right, ring.modulus, width)"]
PINNED[MONTGOMERY]["residue_subtract"] = [
    "mutable borrow: CarryBit = 0",
    "difference: List(ModWord) = subtract_words(left, right, ring.width, mutable borrow)",
    "mutable output: List(ModWord) = List()",
    "carry: CarryBit = 0",
    "width: WordCount = ring.width",
    "modulus: List(ModWord) = ring.modulus",
    "while count(output) < width invariant count(output) <= width",
    "index: ElementCount = ElementCount(count(output) + 1)",
    "sum: Word64 = Word64(limb_at(difference, index)) + Word64(limb_at(modulus, index) * borrow) + carry",
    "output = append(output, low_word(sum))",
    "carry = CarryBit(shift_right(sum, LIMB_BITS))",
    "end while",
    "frozen: List(ModWord) = output",
    "return frozen",
]
PINNED[MONTGOMERY]["multiply"] = ["limb_count: WordCount = ring.width", "return multiply_words(ring, lhs, rhs, limb_count)"]
PINNED[MONTGOMERY]["residue_select"] = ["width: WordCount = ring.width", "return select_words(left, right, width, flag)"]
PINNED[MONTGOMERY]["residue_power"] = ["return power_words(ring, base, exponent)"]
PINNED[MONTGOMERY]["power_words"] = [
    "width: WordCount = ring.width",
    "result: List(ModWord) = residue_one(ring)",
    "for octet in exponent",
    "invariant count(result) == width",
    "for i in 0..OCTET_BITS - 1",
    "invariant count(result) == width",
    "result = multiply_words(ring, result, result, width)",
    "bit: Byte = bit_and(shift_right(octet, OCTET_BITS - 1 - i), Byte(1))",
    "if bit == 1",
    "result = multiply_words(ring, result, base, width)",
    "end if",
    "end for",
    "end for",
    "return result",
]
PINNED[MONTGOMERY]["select_words"] = [
    "left_words: List(ModWord) = fit_words(left, width)",
    "right_words: List(ModWord) = fit_words(right, width)",
    "enabled: Word64 = bit_and(Word64(flag), Word64(1))",
    "mutable selected: List(ModWord) = List()",
    "while count(selected) < width",
    "invariant count(selected) <= width",
    "invariant count(left_words) == width",
    "invariant count(right_words) == width",
    "index: ElementCount = ElementCount(count(selected) + 1)",
    "first: Word64 = bit_and(Word64(left_words[index]), LIMB_MASK)",
    "second: Word64 = bit_and(Word64(right_words[index]), LIMB_MASK)",
    "difference: Word64 = Word64(bit_xor(first, second) * enabled)",
    "selected = append(selected, low_word(bit_xor(first, difference)))",
    "end while",
    "frozen: List(ModWord) = selected",
    "return frozen",
]
PINNED[MONTGOMERY]["zero_words"] = [
    "mutable words: List(ModWord) = List()",
    "while count(words) < size invariant count(words) <= size",
    "words = append(words, ZERO)",
    "end while",
    "frozen: List(ModWord) = words",
    "return frozen",
]
PINNED[MONTGOMERY]["fit_words"] = [
    "if count(words) == width",
    "return words",
    "end if",
    "mutable fitted: List(ModWord) = List()",
    "while count(fitted) < width invariant count(fitted) <= width",
    "slot: ElementCount = ElementCount(count(fitted) + 1)",
    "fitted = append(fitted, limb_at(words, slot))",
    "end while",
    "frozen: List(ModWord) = fitted",
    "return frozen",
]
PINNED[MONTGOMERY]["limb_at"] = [
    "item: @ModWord = get(words, index)",
    "if item?",
    "return item",
    "end if",
    "return ZERO",
]
PINNED[MONTGOMERY]["low_word"] = ["return ModWord(bit_and(value, LIMB_MASK))"]
PINNED[HASH]["sha_256"] = ["return Digest(bytes = sha_256_bytes(data))"]

# Declarations whose text the models read: field order of the groups (the
# named constructions), and the P256Domain constructor's assignments.
DECLARATIONS = {
    P256: [
        "    group JacobianPoint is\n        x_coordinate: List(ModWord)\n        y_coordinate: List(ModWord)\n"
        "        z_coordinate: List(ModWord)\n    end JacobianPoint\n",
        "    group AffinePoint is\n        x_coordinate: List(Byte)\n        y_coordinate: List(Byte)\n"
        "    end AffinePoint\n",
        "        constructor P256Domain(field_arithmetic: Montgomery, scalar_arithmetic: Montgomery,\n"
        "                               coefficient_b: List(ModWord), generator: JacobianPoint) require none is\n"
        "            field = field_arithmetic\n            order = scalar_arithmetic\n"
        "            curve_b = coefficient_b\n            base = generator\n        end P256Domain\n",
    ],
    MONTGOMERY: [],
    HASH: [],
}

# Numeric constants: (file, source pattern, Lean name in P256PointsImpl, Lean value term).
NUMBERS = [
    (P256, r"P256_SCALAR_BYTES = (\d+)", "P256_SCALAR_BYTES"),
    (P256, r"ECDSA_COMPONENTS = (\d+)", "ECDSA_COMPONENTS"),
    (P256, r"UNCOMPRESSED: Byte = (0x[0-9a-fA-F]+)", "UNCOMPRESSED"),
    (P256, r"OCTET_BITS = (\d+)", "OCTET_BITS"),
    (P256, r"ONE_OCTET: Byte = (\d+)", "ONE_OCTET"),
]
# Constants given by an expression over the ones above.
EXPRESSIONS = [
    (P256, "SEC1_BYTES = 1 + 2 * P256_SCALAR_BYTES", "SEC1_BYTES", "1 + 2 * P256_SCALAR_BYTES"),
    (P256, "WORD_BITS = 32", None, None),
    (P256, "WORD_RADIX: Word64 = 2 ** WORD_BITS", None, None),
    (MONTGOMERY, "LIMB_MASK: Word64 = LIMB_RADIX - 1", None, None),
    (MONTGOMERY, "LIMB_RADIX: Word64 = 2 ** LIMB_BITS", None, None),
    (MONTGOMERY, "LIMB_BITS = LIMB_BYTES * OCTET_BITS", None, None),
    (MONTGOMERY, "LIMB_BYTES = 4", None, None),
    (MONTGOMERY, "OCTET_BITS = 8", None, None),
    (MONTGOMERY, "ZERO: ModWord = 0", None, None),
    (MONTGOMERY, "OCTET_MASK: ModWord = 255", None, None),
]
OCTET_LISTS = ["PRIME", "ORDER", "CURVE_B", "BASE_X", "BASE_Y", "PRIME_MINUS_TWO", "ORDER_MINUS_TWO"]
# PRIME and ORDER are the models of P256Domain.
LIST_HOME = {"PRIME": "P256Domain.PRIME", "ORDER": "P256Domain.ORDER"}


def signature(source, name):
    match = re.search(r"\n\s*(function " + name + r"\(.*?) is\n", source, re.S)
    require(match, f"function {name} not found")
    return " ".join(match.group(1).split()) + " is"


def check_pins(sources):
    for rel, functions in SIGNATURES.items():
        for name, want in functions.items():
            have = signature(sources[rel], name).replace("( ", "(")
            require(have == want, f"{name}: signature differs from the pinned one:\n  {have!r}")
    for rel, functions in PINNED.items():
        for name, want in functions.items():
            have = statements(body(sources[rel], name))
            require(have == want, f"{name}: statements differ from the pinned list:\n"
                    + "\n".join(f"  {h!r}" for h in have))
    for rel, texts in DECLARATIONS.items():
        for text in texts:
            require(sources[rel].count(text) == 1, f"declaration changed:\n{text}")


# --- the residue declarations of double_point and add_points -------------

WORD_BINARY = {"multiply": "multiply r", "residue_add": "residueAdd r", "residue_subtract": "residueSub r"}
WORD_UNARY = {"square": "P256PointsImpl.square r", "twice": "P256PointsImpl.twice r"}


class Words:
    def __init__(self, text, names):
        self.tokens, self.index, self.names = tokenize(text), 0, names

    def peek(self):
        return self.tokens[self.index] if self.index < len(self.tokens) else None

    def take(self, expected=None):
        token = self.peek()
        require(token is not None and (expected is None or token == expected), f"expected {expected}, found {token}")
        self.index += 1
        return token

    def expression(self):
        token = self.take()
        if self.peek() == "(":
            self.take("(")
            values = [self.expression()]
            while self.peek() == ",":
                self.take(",")
                values.append(self.expression())
            self.take(")")
            require(values[0] == "RING", f"{token} must take the ring first")
            if token in WORD_BINARY:
                require(len(values) == 3, f"{token} takes two residues")
                return f"({WORD_BINARY[token]} {values[1]} {values[2]})"
            if token in WORD_UNARY:
                require(len(values) == 2, f"{token} takes one residue")
                return f"({WORD_UNARY[token]} {values[1]})"
            raise ValueError(f"unsupported call {token}")
        if token == "ring":
            return "RING"
        fields = {"x_coordinate": "x", "y_coordinate": "y", "z_coordinate": "z"}
        if "." in token:
            owner, field = token.split(".")
            require(owner in self.names and field in fields, f"unsupported field {token}")
            return f"{self.names[owner]}.{fields[field]}"
        require(token in self.names, f"unknown name {token}")
        return self.names[token]

    def run(self):
        value = self.expression()
        require(self.index == len(self.tokens), f"trailing input {self.tokens[self.index:]}")
        return value


def lean_name(name):
    parts = name.split("_")
    return parts[0] + "".join(part.capitalize() for part in parts[1:]) + "S"


DECLARATION = re.compile(r"([a-z_]+): List\(ModWord\) = (.*)")


def translate(text, names, tail):
    lets, rest = [], []
    for statement in statements(text):
        match = DECLARATION.fullmatch(statement)
        if match and not rest:
            name, expression = match.groups()
            require(name not in names, f"{name} declared twice")
            value = Words(expression, names).run()
            names[name] = lean_name(name)
            lets.append(f"  let {names[name]} := {value}")
            continue
        rest.append(statement)
    require(rest == tail, "the statements after the residue declarations changed:\n" + "\n".join(rest))
    return lets


def point_functions(source):
    names = {"point": "pt"}
    lets = translate(body(source, "double_point"), names, DOUBLE_TAIL)
    double = ("def doublePointSource (r : Mont) (pt : WPoint) : WPoint :=\n" + "\n".join(lets) + "\n  ⟨"
              + ", ".join(names[k] for k in ("next_x", "next_y", "next_z")) + "⟩\n")
    names = {"left": "l", "right": "rt"}
    lets = translate(body(source, "add_points"), names, ADD_TAIL)
    n = names
    add = ("def addPointsSource (r : Mont) (l rt : WPoint) : WPoint :=\n" + "\n".join(lets) + "\n"
           f"  let ordinaryS : WPoint := ⟨{n['next_x']}, {n['next_y']}, {n['next_z']}⟩\n"
           f"  let equalS := zeroMask {n['difference']} &&& zeroMask {n['rise']}\n"
           "  let combinedS := choosePoint r ordinaryS (doublePoint r l) equalS\n"
           "  let combinedS := choosePoint r combinedS l (zeroMask rt.z)\n"
           "  choosePoint r combinedS rt (zeroMask l.z)\n")
    return double.replace("RING", "r"), add.replace("RING", "r")


# --- constants ---------------------------------------------------------

def byte_list(source, name):
    match = re.search(r"\n\s*" + name + r": List\(Byte\) = List\((.*?)\)\n", source, re.S)
    require(match, f"constant {name} not found")
    values = [int(item.strip(), 16) for item in match.group(1).replace("\n", " ").split(",")]
    require(all(0 <= value < 256 for value in values), f"{name} has a value outside an octet")
    return values


def constants(sources):
    lines = []
    for rel, pattern, lean in NUMBERS:
        found = re.findall(r"\n\s*" + pattern + r"\n", sources[rel])
        require(len(found) == 1, f"constant {lean} not found once")
        lines.append(f"theorem {lean.lower()}_src : {lean} = {int(found[0], 0)} := rfl")
    for rel, text, lean, value in EXPRESSIONS:
        require(len(re.findall(r"\n\s*" + re.escape(text) + r"\n", sources[rel])) == 1, f"constant changed: {text}")
        if lean:
            lines.append(f"theorem {lean.lower()}_src : {lean} = {value} := rfl")
    lines.append("-- LIMB_MASK = LIMB_RADIX - 1 = 2 ** (LIMB_BYTES * OCTET_BITS) - 1")
    lines.append("theorem limb_mask_src : LIMB_MASK = 2 ^ (4 * 8) - 1 := rfl")
    for name in OCTET_LISTS:
        values = byte_list(sources[P256], name)
        home = LIST_HOME.get(name, name)
        lines.append(f"theorem {name.lower()}_src : {home} = [{', '.join(str(v) for v in values)}] := rfl")
    return "\n".join(lines)


def generate(sources):
    check_pins(sources)
    double, add = point_functions(sources[P256])
    listing = "\n".join(f"{name}:\n" + "\n".join(f"  {s}" for s in stmts)
                        for rel in (P256, MONTGOMERY, HASH) for name, stmts in PINNED[rel].items())
    return f"""import NetCrypto.P256PointsImpl
/-! Generated by tools/check_p256_points.py from net_p256.brava,
net_montgomery.brava and hash.brava. Do not edit.

The statements below are pinned; NetCrypto/P256PointsImpl.lean transcribes
them. The residue declarations of double_point and add_points are
translated below and stated to be `doublePoint` and `addPoints`, and the
constants are stated to be the models'.

{listing}
-/
namespace NetCrypto.P256PointsSource
open NetCrypto.P256Words NetCrypto.P256Encode NetCrypto.MontgomeryImpl NetCrypto.P256PointsImpl

{double}
theorem doublePointSource_eq (r : Mont) (pt : WPoint) : doublePointSource r pt = doublePoint r pt := rfl

{add}
theorem addPointsSource_eq (r : Mont) (l rt : WPoint) : addPointsSource r l rt = addPoints r l rt := rfl

{constants(sources)}

end NetCrypto.P256PointsSource
"""


def main():
    root, proof = Path(sys.argv[1]), Path(sys.argv[2])
    sources = {rel: (root / rel).read_text(encoding="utf-8").replace("\r\n", "\n") for rel in (P256, MONTGOMERY, HASH)}
    text = generate(sources)
    if "--compare" in sys.argv[3:]:
        have = proof.read_text(encoding="utf-8").replace("\r\n", "\n")
        require(have == text, f"{proof} differs from the text the sources generate")
        print(f"{proof} matches the sources")
        return
    proof.write_text(text, encoding="utf-8", newline="\n")
    print(f"wrote {proof}")


if __name__ == "__main__":
    main()
