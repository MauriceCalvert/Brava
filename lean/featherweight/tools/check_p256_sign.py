"""Pin NetP256's ECDSA signing statements and check `add_complete`.

`NetCrypto/P256Sign.lean` models the signing code of
standard_source/NetP256/net_p256.brava by transcription: `ladderC`
(multiply_complete, choose_projective), `affineC` (projective_affine),
the HMAC-DRBG nonce (nonce_start, nonce_candidate, nonce_reseed, the loop
of p256_sign), `signWithNonce` (sign_with_nonce) and `signImpl`
(p256_sign's verify-after-sign). This checker requires every statement of
those functions, of the entry points that call them and of the DER
encoder to be exactly the ones the models were written from, and the
constants the models use to have their pinned values. It translates
`add_complete` statement by statement into Lean (the residue operations
read as field operations, as check_p256_core.py does for double_point and
add_points) and writes NetCrypto/P256SignSource.lean, which proves the
translation is `addC`, the Renes-Costello-Batina formula of
NetCrypto/P256Group.lean whose correctness `P256Sign` uses. A change to
any pinned statement or constant fails the checker; a change to
add_complete that is not the same polynomial map fails the Lean check.

Usage (from lean/featherweight):
  python tools/check_p256_sign.py ../.. NetCrypto/P256SignSource.lean [--compare]
then: lake env lean NetCrypto/P256SignSource.lean
"""
import re
import sys
from pathlib import Path

from check_p256_core import body, require, residue, statements

P256 = "standard_source/NetP256/net_p256.brava"

CONSTANTS = [
    "P256_SCALAR_BYTES = 32",
    "P256_FRESH_BYTES = 32",
    "MAX_NONCE_CANDIDATES = 64",
    "ZERO_OCTET: Byte = 0",
    "ONE_OCTET: Byte = 1",
    "HIGH_BIT: Byte = 0x80",
    "DER_SEQUENCE: Byte = 0x30",
    "DER_INTEGER: Byte = 0x02",
    "UNCOMPRESSED: Byte = 0x04",
]

PINNED = {
    'p256_signing_public': [
        'if not valid_scalar(domain, secret)',
        'return NONE',
        'end if',
        'point: @AffinePoint = projective_affine(domain.field, multiply_complete(domain.field, domain.curve_b, projective_base(domain), secret))',
        'if not point?',
        'return NONE',
        'end if',
        'return List(UNCOMPRESSED) & point.x_coordinate & point.y_coordinate',
    ],
    'p256_sign': [
        'public_key: @List(Byte) = p256_signing_public(domain, secret)',
        'key: @List(ModWord) = from_bytes(domain.order, secret)',
        'hashed: Digest = sha_256(message)',
        'digest: @List(ModWord) = from_bytes_reduced(domain.order, hashed.bytes)',
        'if not public_key? or not key? or not digest?',
        'return NONE',
        'end if',
        'digest_octets: @List(Byte) = to_bytes(domain.order, digest, P256_SCALAR_BYTES)',
        'if not digest_octets?',
        'return NONE',
        'end if',
        'mutable state: NonceState = nonce_start(secret & digest_octets & fresh)',
        'for _ in 1..MAX_NONCE_CANDIDATES',
        'state = nonce_candidate(state)',
        'signature: @List(Byte) = sign_with_nonce(domain, key, digest, state.value)',
        'if signature?',
        'if verify_ecdsa_sha256(domain, public_key, message, signature)',
        'return signature',
        'end if',
        'return NONE',
        'end if',
        'state = nonce_reseed(state)',
        'end for',
        'return NONE',
    ],
    'sign_with_nonce': [
        'nonce: @List(ModWord) = from_bytes(domain.order, candidate)',
        'if not nonce? or zero_mask(nonce) == 1',
        'return NONE',
        'end if',
        'point: @AffinePoint = projective_affine(domain.field, multiply_complete(domain.field, domain.curve_b, projective_base(domain), candidate))',
        'if not point?',
        'return NONE',
        'end if',
        'component_r: @List(ModWord) = from_bytes_reduced(domain.order, point.x_coordinate)',
        'if not component_r? or zero_mask(component_r) == 1',
        'return NONE',
        'end if',
        'inverse: List(ModWord) = residue_power(domain.order, nonce, ORDER_MINUS_TWO)',
        'component_s: List(ModWord) = multiply(domain.order, inverse, residue_add(domain.order, digest, multiply(domain.order, component_r, key)))',
        'if zero_mask(component_s) == 1',
        'return NONE',
        'end if',
        'raw_r: @List(Byte) = to_bytes(domain.order, component_r, P256_SCALAR_BYTES)',
        'raw_s: @List(Byte) = to_bytes(domain.order, component_s, P256_SCALAR_BYTES)',
        'if not raw_r? or not raw_s?',
        'return NONE',
        'end if',
        'return der_signature(raw_r, raw_s)',
    ],
    'projective_base': [
        'return ProjectivePoint(x_coordinate = domain.base.x_coordinate, y_coordinate = domain.base.y_coordinate, z_coordinate = residue_one(domain.field))',
    ],
    'sign_p256': [
        'prepare_secret_scope()',
        'with protected: SecretMemoryScope = new_secret_scope()',
        'enter_secret_scope()',
        'return sign_protected(private_key, message)',
        'end with',
    ],
    'p256_public_key': [
        'prepare_secret_scope()',
        'with protected: SecretMemoryScope = new_secret_scope()',
        'enter_secret_scope()',
        'return public_protected(private_key)',
        'end with',
    ],
    'verify_p256': [
        'domain: @P256Domain = p256_domain()',
        'return domain? and verify_ecdsa_sha256(domain, public_key, message, signature)',
    ],
    'sign_protected': [
        'domain: @P256Domain = p256_domain()',
        'if not domain?',
        'return Result.Err(error = "P-256 is unavailable")',
        'end if',
        'fresh: @List(Byte) = fresh_entropy()',
        'if not fresh?',
        'return Result.Err(error = "the system entropy source failed")',
        'end if',
        'signed: @List(Byte) = p256_sign(domain, private_key, message, fresh)',
        'if not signed?',
        'return Result.Err(error = "P-256 signing failed: an invalid key or a signature that does not verify")',
        'end if',
        'return Result.Ok(value = signed)',
    ],
    'public_protected': [
        'domain: @P256Domain = p256_domain()',
        'if not domain?',
        'return List()',
        'end if',
        'derived: @List(Byte) = p256_signing_public(domain, private_key)',
        'if not derived?',
        'return List()',
        'end if',
        'return derived',
    ],
    'fresh_entropy': [
        'try',
        'bytes: List(Byte) = Random.system_entropy()',
        'if count(bytes) < P256_FRESH_BYTES',
        'return NONE',
        'end if',
        'return slice(bytes, 1..P256_FRESH_BYTES)',
        'when panic(failure)',
        'return NONE',
        'end try',
    ],
    'nonce_start': [
        'initial_value: List(Byte) = repeat(List(ONE_OCTET), P256_SCALAR_BYTES)',
        'initial_key: List(Byte) = repeat(List(ZERO_OCTET), P256_SCALAR_BYTES)',
        'first_key: Digest = hmac_256(initial_key, initial_value, List(ZERO_OCTET), seed)',
        'first_value: Digest = hmac_256(first_key.bytes, initial_value)',
        'second_key: Digest = hmac_256(first_key.bytes, first_value.bytes, List(ONE_OCTET), seed)',
        'second_value: Digest = hmac_256(second_key.bytes, first_value.bytes)',
        'return NonceState(key = second_key.bytes, value = second_value.bytes)',
    ],
    'nonce_candidate': [
        'next_value: Digest = hmac_256(state.key, state.value)',
        'return NonceState(key = state.key, value = next_value.bytes)',
    ],
    'nonce_reseed': [
        'next_key: Digest = hmac_256(state.key, state.value, List(ZERO_OCTET), List())',
        'next_value: Digest = hmac_256(next_key.bytes, state.value)',
        'return NonceState(key = next_key.bytes, value = next_value.bytes)',
    ],
    'der_signature': [
        'first: List(Byte) = der_integer(raw_r)',
        'second: List(Byte) = der_integer(raw_s)',
        'return List(DER_SEQUENCE, Byte(count(first) + count(second))) & first & second',
    ],
    'der_integer': [
        'mutable start: ElementCount = 1',
        'while start < count(raw) and raw[start] == ZERO_OCTET',
        'start += 1',
        'end while',
        'digits: List(Byte) = slice(raw, start..count(raw))',
        'if bit_and(digits[1], HIGH_BIT) <> 0',
        'return List(DER_INTEGER, Byte(count(digits) + 1), ZERO_OCTET) & digits',
        'end if',
        'return List(DER_INTEGER, Byte(count(digits))) & digits',
    ],
    'choose_projective': [
        'return ProjectivePoint(x_coordinate = residue_select(ring, left.x_coordinate, right.x_coordinate, flag), y_coordinate = residue_select(ring, left.y_coordinate, right.y_coordinate, flag), z_coordinate = residue_select(ring, left.z_coordinate, right.z_coordinate, flag))',
    ],
    'multiply_complete': [
        'result: ProjectivePoint = ProjectivePoint(x_coordinate = residue_zero(ring), y_coordinate = residue_one(ring), z_coordinate = residue_zero(ring))',
        'for octet in scalar',
        'for i in 0..OCTET_BITS - 1',
        'bit: CarryBit = CarryBit(bit_and(shift_right(octet, OCTET_BITS - 1 - i), ONE_OCTET))',
        'doubled: ProjectivePoint = add_complete(ring, b, result, result)',
        'added: ProjectivePoint = add_complete(ring, b, doubled, base)',
        'result = choose_projective(ring, doubled, added, bit)',
        'end for',
        'end for',
        'return result',
    ],
    'projective_affine': [
        'if zero_mask(point.z_coordinate) == 1',
        'return NONE',
        'end if',
        'inverse: List(ModWord) = residue_power(ring, point.z_coordinate, PRIME_MINUS_TWO)',
        'coordinate_x: @List(Byte) = to_bytes(ring, multiply(ring, point.x_coordinate, inverse), P256_SCALAR_BYTES)',
        'coordinate_y: @List(Byte) = to_bytes(ring, multiply(ring, point.y_coordinate, inverse), P256_SCALAR_BYTES)',
        'if coordinate_x? and coordinate_y?',
        'return AffinePoint(x_coordinate = coordinate_x, y_coordinate = coordinate_y)',
        'end if',
        'return NONE',
    ],
}


DECLARATION = re.compile(r"([a-z_]+): List\(ModWord\) = (.*)")
RESULT = re.compile(r"return ProjectivePoint\(x_coordinate = (.*), y_coordinate = (.*), z_coordinate = (.*)\)")


def lean_name(name):
    parts = name.split("_")
    return parts[0] + "".join(part.capitalize() for part in parts[1:]) + "S"


def translate_add_complete(text):
    names = {"left": "l", "right": "r", "b": "b"}
    lines = []
    found = None
    for statement in statements(text):
        match = DECLARATION.fullmatch(statement)
        if match:
            require(found is None, "add_complete: a declaration follows the return")
            name, expression = match.groups()
            require(name not in names, f"add_complete: {name} is declared twice")
            names[name] = lean_name(name)
            lines.append(f"  let {names[name]} := {residue(expression, names)}")
            continue
        result = RESULT.fullmatch(statement)
        require(result and found is None, f"unsupported statement in add_complete: {statement}")
        found = "  ⟨" + ", ".join(residue(part, names) for part in result.groups()) + "⟩"
    require(found is not None, "add_complete has no return")
    return "def addCompleteSource (b : F) (l r : Jacobian F) : Jacobian F :=\n" + "\n".join(lines) + "\n" + found + "\n"


def max_candidates(source):
    match = re.search(r"\n    MAX_NONCE_CANDIDATES = (\d+)\n", source)
    require(match, "MAX_NONCE_CANDIDATES not found")
    return int(match.group(1))


def generate(source):
    for constant in CONSTANTS:
        require(re.search(r"\n    " + re.escape(constant) + r"\n", source), f"constant changed or missing: {constant}")
    for name, want in PINNED.items():
        have = statements(body(source, name))
        require(have == want, f"{name}: statements differ from the pinned list:\n"
                + "\n".join(f"  {h!r}" for h in have))
    add = translate_add_complete(body(source, "add_complete"))
    listing = "\n".join(f"{name}:\n" + "\n".join(f"  {s}" for s in stmts) for name, stmts in PINNED.items())
    constants = "\n".join(f"  {c}" for c in CONSTANTS)
    return f"""import NetCrypto.P256Sign
/-! Generated by tools/check_p256_sign.py from net_p256.brava. Do not edit.
The statements and constants below are pinned; NetCrypto/P256Sign.lean
transcribes them.

constants:
{constants}
{listing}
-/
namespace NetCrypto.P256SignSource
open NetCrypto.P256Points NetCrypto.P256Group NetCrypto.P256Sign

variable {{F : Type}} [Lean.Grind.Field F]

{add}
/-- `add_complete` is the complete addition `addC` of Renes, Costello and
Batina for a = -3 (the point is read as the triple of its coordinates). -/
theorem addCompleteSource_eq (b : F) (l r : Jacobian F) :
    ((addCompleteSource b l r).x, (addCompleteSource b l r).y, (addCompleteSource b l r).z) =
      addC b (l.x, l.y, l.z) (r.x, r.y, r.z) := by
  simp only [addCompleteSource, addC, twice, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-- `MAX_NONCE_CANDIDATES`, the fuel `signImpl` gives the nonce loop. -/
def maxNonceCandidatesS : Nat := {max_candidates(source)}
theorem maxNonceCandidates_source : maxNonceCandidatesS = 64 := rfl

end NetCrypto.P256SignSource

#print axioms NetCrypto.P256SignSource.addCompleteSource_eq
"""


def main():
    root, proof = Path(sys.argv[1]), Path(sys.argv[2])
    text = generate((root / P256).read_text(encoding="utf-8").replace("\r\n", "\n"))
    if "--compare" in sys.argv[3:]:
        have = proof.read_text(encoding="utf-8").replace("\r\n", "\n")
        require(have == text, f"{proof} differs from the text the sources generate")
        print(f"{proof} matches the sources")
        return
    proof.write_text(text, encoding="utf-8", newline="\n")
    print(f"wrote {proof}")


if __name__ == "__main__":
    main()
