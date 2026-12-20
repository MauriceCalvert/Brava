"""Curve25519 and NetX25519 mutants for tools/mutate_tls_crypto.py (checker: check_x25519.py)."""
C = "standard_source/Curve25519/curve_25519.brava"
N = "standard_source/NetX25519/net_x25519.brava"
F = "standard_source/Field25519/field_25519.brava"
FILES = [C, N, F]
K = "check_x25519.py"
MUTANTS = [
    ("XC1", C, "if position < 3", "if position < 2", "clamp clears bits 0..1 only", K),
    ("XC2", C, "if position == CURVE_BITS - 1", "if position == CURVE_BITS - 2", "clamp sets bit 253", K),
    ("XC3", C, "bit_and(Word64(position), Word64(7))", "bit_and(Word64(position), Word64(3))",
     "scalar_bit reads the wrong bit of the octet", K),
    ("XC4", C, "ElementCount(shift_right(Word64(position), 3) + 1)", "ElementCount(shift_right(Word64(position), 3))",
     "scalar_bit reads the previous octet", K),
    ("XC5", C, "LADDER_A24: List(Byte) = List(0x41,", "LADDER_A24: List(Byte) = List(0x42,", "a24 off by one", K),
    ("XC6", C, "BASE_POINT: List(Byte) = List(9,", "BASE_POINT: List(Byte) = List(8,", "base point u = 8", K),
    ("XC7", C, "field_multiply(gap, field_add(sum_squared, field_multiply(factor, gap)))",
     "field_multiply(gap, field_add(difference_squared, field_multiply(factor, gap)))",
     "z_2 = E (BB + a24 E): the a24 = 121666 form with the 121665 constant", K),
    ("XC8", C, "field_multiply(reference, field_square(field_subtract(diagonal, opposite)))",
     "field_multiply(factor, field_square(field_subtract(diagonal, opposite)))", "z_3 multiplied by a24, not x_1", K),
    ("XC9", C, "diagonal: FieldValue = field_multiply(difference_right, sum_left)",
     "diagonal: FieldValue = field_multiply(sum_right, sum_left)", "DA computed as C * A", K),
    ("XC10", C, "second_x: FieldValue = field_square(field_add(diagonal, opposite))",
     "second_x: FieldValue = field_square(field_subtract(diagonal, opposite))", "x_3 = (DA - CB)^2", K),
    ("XC11", C, "        left, right = swap_points(left, right, swap)\n",
     "        left, right = swap_points(left, right, 0)\n", "final conditional swap dropped", K),
    ("XC12", C, "            swap = active\n", "            swap = 0\n", "swap state not carried", K),
    ("XC13", C, "initial: FieldValue = decode_fixed_field(peer)", "initial: FieldValue = decode_fixed_field(secret)",
     "ladder starts from the scalar", K),
    ("XC14", C, "for i in 0..CURVE_BITS - 1", "for i in 1..CURVE_BITS - 1", "ladder skips bit 254 (pinned)", K),
    ("XC15", C, "field_multiply(left.x_coordinate, field_inverse(left.z_coordinate))",
     "field_multiply(left.z_coordinate, field_inverse(left.x_coordinate))", "result z_2 / x_2", K),
    ("XN1", N, "if combined == 0", "if combined == 1", "all-zero test inverted", K),
    ("XN2", N, "combined = bit_or(combined, octet)", "combined = bit_and(combined, octet)",
     "all-zero test folds with and", K),
    ("XN3", N, "count(secret) <> FIELD_BYTES or count(peer) <> FIELD_BYTES",
     "count(secret) <> FIELD_BYTES or count(peer) < FIELD_BYTES", "agree accepts a long peer value", K),
    ("XN4", N, "        if count(secret) <> FIELD_BYTES\n            return NONE",
     "        if count(secret) > FIELD_BYTES\n            return NONE", "public accepts a short secret (pinned)", K),
    ("XN5", N, "        if combined == 0\n            return NONE\n        end if\n", "",
     "all-zero rejection removed (pinned)", K),
]
