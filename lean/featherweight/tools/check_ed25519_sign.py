"""Check the Ed25519 signing source of NetEd25519 against the Lean model
NetCrypto/Ed25519Sign.lean (finding #2241, step S3 of
docs/implement/net_server_plan.md).

The checker reads standard_source/NetEd25519/net_ed25519.brava (and
Field25519 for its constants) and works as tools/check_ed25519.py does,
whose translator it reuses: for every modelled signing function it requires
the statements to match a pinned list (the exact text, or `~PREFIX` when
the rest of the statement is translated), translates the code into a Lean
term over Nat, and writes a theorem that the Lean model definition equals
the translation (`rfl`). Translated: octet_at, secret_scalar,
encode_multiple, encode_point, choose_field, choose_point, multiply_secret,
add_octets, add_scalar, select_scalar, reduce_scalar, multiply_scalar,
ed25519_signing_public and ed25519_signature (the verify-after-sign). The
loop skeletons are pinned and checked once by a reader against the Lean
definitions. The entry points that run the signing in the runtime's
secret-memory scope (sign_ed25519, ed25519_public_key, sign_protected,
public_protected and the SecretMemoryScope class) are pinned statement
by statement and not modelled.

Usage (from lean/featherweight):
  python tools/check_ed25519_sign.py ../.. NetCrypto/Ed25519SignSource.lean [--compare]
"""
import argparse
import re
from pathlib import Path

import check_tls_crypto as base
from check_tls_crypto import body, constants, pinned, require, statements, theorem
import check_aes_gcm as gcm
from check_ed25519 import (ED_CALLS, ED_LISTS, EdRun, Section, ed_loop, ed_ret, expr, rng, rhs)

base.CONVERSIONS.update({"FieldLimb", "FieldValue", "DoubleOctet"})

ED = "standard_source/NetEd25519/net_ed25519.brava"
FIELD = "standard_source/Field25519/field_25519.brava"

SIGN_CALLS = dict(ED_CALLS, verify_ed25519="verifyEd25519", octet_at="octetAt", secret_scalar="secretScalar",
                  encode_multiple="encodeMultiple", encode_point="encodePoint", choose_field="chooseField",
                  choose_point="choosePoint", multiply_secret="multiplySecret", add_octets="addOctets",
                  add_scalar="addScalar", select_scalar="selectScalar", reduce_scalar="reduceScalar",
                  multiply_scalar="multiplyScalar", swap_fields="swapFields")
SIGN_LISTS = dict(ED_LISTS, ZERO_SCALAR="zeroScalar")

PINNED_ONLY = {
    'sign_ed25519': [
        'prepare_secret_scope()',
        'with protected: SecretMemoryScope = new_secret_scope()',
        'enter_secret_scope()',
        'return sign_protected(private_key, message)',
        'end with',
    ],
    'ed25519_public_key': [
        'prepare_secret_scope()',
        'with protected: SecretMemoryScope = new_secret_scope()',
        'enter_secret_scope()',
        'return public_protected(private_key)',
        'end with',
    ],
    'sign_protected': [
        'signed: @List(Byte) = ed25519_signature(private_key, message)',
        'if not signed?',
        'return Result.Err(error = "Ed25519 signing failed: a key that is not 32 octets, a message over '
        'MAX_LENGTH - 64 octets or a signature that does not verify")',
        'end if',
        'return Result.Ok(value = signed)',
    ],
    'public_protected': [
        'derived: @List(Byte) = ed25519_signing_public(private_key)',
        'if not derived?',
        'return List()',
        'end if',
        'return derived',
    ],
    'new_secret_scope': ['return SecretMemoryScope(TRUE)'],
    'release': ['if scope.active', 'leave_secret_scope()', 'end if'],
}

EXTERNALS = [
    ('prepare_secret_scope', 'brava_rt_secret_scope_prepare'),
    ('enter_secret_scope', 'brava_rt_secret_scope_enter'),
    ('leave_secret_scope', 'brava_rt_secret_scope_leave'),
]

CONSTANTS = ["CLAMP_LOW: Byte = 0xF8", "CLAMP_HIGH: Byte = 0x3F", "CLAMP_BIT: Byte = 0x40",
             "LOW_MASK: DoubleOctet = 255", "DOUBLE_MASK: Word64 = 511", "FULL_MASK: Byte = 255",
             "OCTET_BITS = 8", "SIGN_BIT = OCTET_BITS - 1", "ONE_OCTET: Byte = 1",
             "SIGNATURE_BYTES = 2 * FIELD_BYTES"]


def sign_section(src, field_src):
    raw = constants(src, field_src)

    def const(name):
        if name == "MAX_LENGTH":
            return 2 ** 32
        if name in SIGN_LISTS:
            return SIGN_LISTS[name]
        return raw(name)

    sec = Section(const, SIGN_CALLS, fields={"x_coordinate": "x", "y_coordinate": "y", "z_coordinate": "z",
                                             "xy_coordinate": "t"})
    out = []
    for c in CONSTANTS:
        require(re.search(r"^    " + re.escape(c) + r"$", src, re.M), f"constant changed or missing: {c}")
    for name, want in PINNED_ONLY.items():
        pinned(src, name, want)
    for name, symbol in EXTERNALS:
        require(re.search(r"function " + name + r"\(\) require none ensure none\n\s+is external \"\" \""
                          + symbol + "\"", src), f"{name} must be the external {symbol}")
    m = re.search(r"^    ZERO_SCALAR: List\(Byte\) = List\((.*?)\)$", src, re.M | re.S)
    require(m, "constant ZERO_SCALAR")
    values = [int(v.strip(), 0) for v in m.group(1).replace("\n", " ").split(",")]
    require(values == [0] * 32, "ZERO_SCALAR is 32 zero octets")
    out.append("theorem zero_scalar_src : zeroScalar = List.replicate 32 0 := rfl\n")
    oa = pinned(src, "octet_at", ["octet: @Byte = get(bytes, index)", "if octet?", "return octet", "end if",
                                  "return 0"])
    out.append("theorem octet_at_src (bytes : List Nat) (index : Nat) :\n    octetAt bytes index =\n"
               "      (match bytes[index - 1]? with | some octet => octet | none => 0) := rfl\n")
    ss = pinned(src, "secret_scalar", [
        "low: List(Byte) = left(expanded, FIELD_BYTES)",
        "first: Byte = bit_and(octet_at(low, 1), CLAMP_LOW)",
        "last: Byte = bit_or(bit_and(octet_at(low, FIELD_BYTES), CLAMP_HIGH), CLAMP_BIT)",
        "return List(first) & right(left(low, FIELD_BYTES - 1), FIELD_BYTES - 2) & List(last)"])
    out.append(theorem("secret_scalar_src", "(expanded : List Nat)", "secretScalar expanded",
                       ed_ret(ss, {"expanded": "expanded"}, sec)))
    em = pinned(src, "encode_multiple", [
        "parameter: FieldValue = decode_fixed_field(CURVE_D)",
        "root: FieldValue = decode_fixed_field(SQRT_MINUS_ONE)",
        "base: @EdwardsPoint = decode_point(BASEPOINT, parameter, root)",
        "if not base?", "return List()", "end if",
        "return encode_point(multiply_secret(base, scalar, field_add(parameter, parameter)))"])
    out.append(theorem("encode_multiple_src", "(scalar : List Nat)", "encodeMultiple scalar",
                       ed_ret(em, {"scalar": "scalar"}, sec)))
    ep = pinned(src, "encode_point", [
        "inverse: FieldValue = field_inverse(point.z_coordinate)",
        "x_octets: List(Byte) = encode_field(field_multiply(point.x_coordinate, inverse))",
        "y_octets: List(Byte) = encode_field(field_multiply(point.y_coordinate, inverse))",
        "sign: Byte = shift_left(bit_and(octet_at(x_octets, 1), ONE_OCTET), SIGN_BIT)",
        "return left(y_octets, FIELD_BYTES - 1) & List(bit_or(octet_at(y_octets, FIELD_BYTES), sign))"])
    out.append(theorem("encode_point_src", "(point : EdPoint)", "encodePoint point",
                       ed_ret(ep, {"point": "point"}, sec)))
    pinned(src, "choose_field", ["chosen: FieldValue, unused: FieldValue = swap_fields(left, right, flag)",
                                 "return chosen"])
    out.append(theorem("choose_field_src", "(left right : List Nat) (flag : Nat)", "chooseField left right flag",
                       "(swapFields left right flag).1"))
    cp = pinned(src, "choose_point", [
        "return EdwardsPoint(x_coordinate = choose_field(left.x_coordinate, right.x_coordinate, flag), "
        "y_coordinate = choose_field(left.y_coordinate, right.y_coordinate, flag), "
        "z_coordinate = choose_field(left.z_coordinate, right.z_coordinate, flag), "
        "xy_coordinate = choose_field(left.xy_coordinate, right.xy_coordinate, flag))"])
    out.append(theorem("choose_point_src", "(left right : EdPoint) (flag : Nat)", "choosePoint left right flag",
                       ed_ret(cp, {"left": "left", "right": "right", "flag": "flag"}, sec)))
    ms = pinned(src, "multiply_secret", [
        "result: EdwardsPoint = identity()", "multiple: EdwardsPoint = base", "for octet in scalar",
        "bits: Byte = octet", "for _ in 1..OCTET_BITS", "flag: CarryBit = CarryBit(bit_and(bits, ONE_OCTET))",
        "result = choose_point(result, add_points(result, multiple, twice_d), flag)",
        "multiple = add_points(multiple, multiple, twice_d)", "bits = shift_right(bits, 1)", "end for", "end for",
        "return result"])
    step = ed_loop(ms[5:9], {"result": "st.1", "multiple": "st.2.1", "bits": "st.2.2", "twice_d": "twice_d"}, sec,
                   ["result", "multiple", "bits"])
    out.append(theorem("sec_bit_src", "(twice_d : List Nat) (st : EdPoint × EdPoint × Nat) (k : Nat)",
                       "secBit twice_d st k", step))
    out.append(theorem("sec_octet_src", "(twice_d : List Nat) (st : EdPoint × EdPoint) (octet : Nat)",
                       "secOctet twice_d st octet",
                       f"(let r := {rng(ms[4], const)}.foldl (secBit twice_d) (st.1, st.2, octet); (r.1, r.2.1))"))
    out.append(theorem("multiply_secret_src", "(base : EdPoint) (scalar twice_d : List Nat)",
                       "multiplySecret base scalar twice_d",
                       f"(scalar.foldl (secOctet twice_d) ({expr(rhs(ms[0]), {}, sec)}, base)).1"))
    ao = pinned(src, "add_octets", [
        "left_byte: Word64 = bit_and(Word64(left), Word64(LOW_MASK))",
        "right_byte: Word64 = bit_and(Word64(right), Word64(LOW_MASK))",
        "carry_bit: Word64 = bit_and(Word64(carry), Word64(1))",
        "return DoubleOctet(bit_and(left_byte + right_byte + carry_bit, DOUBLE_MASK))"])
    out.append(theorem("add_octets_src", "(left right carry : Nat)", "addOctets left right carry",
                       ed_ret(ao, {"left": "left", "right": "right", "carry": "carry"}, sec)))
    ad = pinned(src, "add_scalar", [
        "mutable carry: CarryBit = initial_carry", "mutable borrow: CarryBit = 0",
        "mutable unreduced: List(Byte) = List()", "mutable reduced: List(Byte) = List()",
        "for index in 1..FIELD_BYTES",
        "sum: DoubleOctet = add_octets(octet_at(left, index), octet_at(right, index), carry)",
        "carry = CarryBit(bit_and(shift_right(sum, OCTET_BITS), DoubleOctet(1)))",
        "digit: Byte = Byte(bit_and(sum, LOW_MASK))",
        "difference: DoubleOctet = add_octets(digit, bit_xor(octet_at(ORDER, index), FULL_MASK), "
        "bit_xor(borrow, CarryBit(1)))",
        "borrow = bit_xor(CarryBit(bit_and(shift_right(difference, OCTET_BITS), DoubleOctet(1))), CarryBit(1))",
        "unreduced = append(unreduced, digit)",
        "reduced = append(reduced, Byte(bit_and(difference, LOW_MASK)))", "end for",
        "kept: List(Byte) = unreduced", "subtracted: List(Byte) = reduced",
        "return select_scalar(kept, subtracted, Byte(255 * borrow))"])
    step = ed_loop(ad[5:12], {"left": "left", "right": "right", "index": "index", "carry": "st.1",
                              "borrow": "st.2.1", "unreduced": "st.2.2.1", "reduced": "st.2.2.2"}, sec,
                   ["carry", "borrow", "unreduced", "reduced"])
    out.append(theorem("add_step_src", "(left right : List Nat) (st : Nat × Nat × List Nat × List Nat) (index : Nat)",
                       "addStep left right st index", step))
    fin = ed_ret(ad[13:16], {"unreduced": "r.2.2.1", "reduced": "r.2.2.2", "borrow": "r.2.1"}, sec)
    out.append(theorem("add_scalar_src", "(left right : List Nat) (initial_carry : Nat)",
                       "addScalar left right initial_carry",
                       f"(let r := {rng(ad[4], const)}.foldl (addStep left right) (initial_carry, 0, [], []); {fin})"))
    sl = pinned(src, "select_scalar", [
        "mutable output: List(Byte) = List()", "for index in 1..FIELD_BYTES",
        "output = append(output, bit_xor(octet_at(right, index), bit_and(bit_xor(octet_at(left, index), "
        "octet_at(right, index)), mask)))", "end for", "finished: List(Byte) = output", "return finished"])
    step = ed_loop(sl[2:3], {"left": "left", "right": "right", "mask": "mask", "index": "index", "output": "output"},
                   sec, ["output"])
    out.append(theorem("select_scalar_src", "(left right : List Nat) (mask : Nat)", "selectScalar left right mask",
                       f"{rng(sl[1], const)}.foldl (fun output index => {step}) []"))
    rs = pinned(src, "reduce_scalar", [
        "mutable result: List(Byte) = ZERO_SCALAR", "for index in 1..count(bytes)",
        "octet: Byte = octet_at(bytes, ElementCount(count(bytes) + 1 - index))", "for bit in 0..OCTET_BITS - 1",
        "result = add_scalar(result, result, CarryBit(bit_and(shift_right(octet, SIGN_BIT - bit), ONE_OCTET)))",
        "end for", "end for", "finished: List(Byte) = result", "return finished"])
    inner = ed_loop(rs[4:5], {"result": "result", "octet": "octet", "bit": "bit"}, sec, ["result"])
    out.append(theorem("reduce_bit_src", "(octet : Nat) (result : List Nat) (bit : Nat)",
                       "reduceBit octet result bit", inner))
    r = EdRun({"bytes": "bytes", "index": "index"}, sec)
    r.run(rs[2:3])
    out.append(theorem("reduce_octet_src", "(bytes result : List Nat) (index : Nat)",
                       "reduceOctet bytes result index",
                       r.wrap(f"{rng(rs[3], const)}.foldl (reduceBit {r.env['octet']}) result")))
    require(rs[1] == "for index in 1..count(bytes)", "reduce_scalar loop")
    out.append(theorem("reduce_scalar_src", "(bytes : List Nat)", "reduceScalar bytes",
                       f"(List.range' 1 bytes.length).foldl (reduceOctet bytes) {const('ZERO_SCALAR')}"))
    mu = pinned(src, "multiply_scalar", [
        "mutable result: List(Byte) = ZERO_SCALAR", "for index in 1..FIELD_BYTES",
        "octet: Byte = octet_at(right, FIELD_BYTES + 1 - index)", "for bit in 0..OCTET_BITS - 1",
        "flag: CarryBit = CarryBit(bit_and(shift_right(octet, SIGN_BIT - bit), ONE_OCTET))",
        "result = add_scalar(add_scalar(result, result, 0), select_scalar(left, ZERO_SCALAR, Byte(255 * flag)), 0)",
        "end for", "end for", "finished: List(Byte) = result", "return finished"])
    inner = ed_loop(mu[4:6], {"result": "result", "octet": "octet", "bit": "bit", "left": "left"}, sec, ["result"])
    out.append(theorem("multiply_bit_src", "(left : List Nat) (octet : Nat) (result : List Nat) (bit : Nat)",
                       "multiplyBit left octet result bit", inner))
    r = EdRun({"right": "right", "index": "index"}, sec)
    r.run(mu[2:3])
    out.append(theorem("multiply_octet_src", "(left right result : List Nat) (index : Nat)",
                       "multiplyOctet left right result index",
                       r.wrap(f"{rng(mu[3], const)}.foldl (multiplyBit left {r.env['octet']}) result")))
    out.append(theorem("multiply_scalar_src", "(left right : List Nat)", "multiplyScalar left right",
                       f"{rng(mu[1], const)}.foldl (multiplyOctet left right) {const('ZERO_SCALAR')}"))
    sp = pinned(src, "ed25519_signing_public", [
        "if count(seed) <> FIELD_BYTES", "return NONE", "end if", "expanded: Digest = sha_512(seed)",
        "return encode_multiple(secret_scalar(expanded.bytes))"])
    out.append(theorem("signing_public_src", "(seed : List Nat)", "signingPublic seed",
                       ed_ret(sp, {"seed": "seed"}, sec, some=True)))
    sg = pinned(src, "ed25519_signature", [
        "if count(seed) <> FIELD_BYTES or count(message) > MAX_LENGTH - SIGNATURE_BYTES", "return NONE", "end if",
        "expanded: Digest = sha_512(seed)", "scalar: List(Byte) = secret_scalar(expanded.bytes)",
        "public_key: List(Byte) = encode_multiple(scalar)", "prefix: List(Byte) = right(expanded.bytes, FIELD_BYTES)",
        "nonce_hash: Digest = sha_512(prefix & message)", "nonce: List(Byte) = reduce_scalar(nonce_hash.bytes)",
        "commitment: List(Byte) = encode_multiple(nonce)",
        "challenge: Digest = sha_512(commitment & public_key & message)",
        "product: List(Byte) = multiply_scalar(reduce_scalar(scalar), reduce_scalar(challenge.bytes))",
        "signature: List(Byte) = commitment & add_scalar(nonce, product, 0)",
        "if verify_ed25519(public_key, message, signature)", "return signature", "end if", "return NONE"])
    out.append(theorem("signature_src", "(seed message : List Nat)", "signature seed message",
                       ed_ret(sg, {"seed": "seed", "message": "message"}, sec, some=True)))
    return "\n".join(out)


HEADER = """import NetCrypto.Ed25519Sign
/-! Generated by tools/check_ed25519_sign.py from the Brava source of
NetEd25519's signing. Each theorem states that a Lean model definition of
NetCrypto/Ed25519Sign.lean is the translation of the source text (package
constants replaced by their values). The secret-memory entry points
sign_ed25519, ed25519_public_key, sign_protected, public_protected and the
SecretMemoryScope class are pinned statement by statement. Do not edit. -/
namespace NetCrypto.Ed25519SignSource
set_option linter.unusedVariables false
open NetCrypto.Field25519Impl NetCrypto.Ed25519Impl NetCrypto.Ed25519Sign

"""


def generate(root):
    read = lambda rel: (root / rel).read_text(encoding="utf-8").replace("\r\n", "\n")
    field_src = gcm.strip_comments(read(FIELD))
    src = gcm.strip_comments(read(ED))
    return HEADER + sign_section(src, field_src) + "\nend NetCrypto.Ed25519SignSource\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("root", type=Path)
    parser.add_argument("proof", type=Path)
    parser.add_argument("--compare", action="store_true")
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
