"""Hash.to_hex / hex_digit mutants for tools/mutate_tls_crypto.py (checker: check_hash_hex.py)."""
H = "standard_source/Hash/hash.brava"
FILES = [H]
K = "check_hash_hex.py"
MUTANTS = [
    ("HX1", H, "HEX_LETTER_GAP * letter)", "HEX_LETTER_GAP * nibble)", "letter gap scaled by the nibble", K),
    ("HX2", H, "shift_right(Word64(nibble) + 6, 4)", "shift_right(Word64(nibble) + 5, 4)", "'f' threshold off by one", K),
    ("HX3", H, "HexNibble(bit_and(n, Word64(0xF)))", "HexNibble(bit_and(n, Word64(0x7)))", "three-bit nibble", K),
    ("HX4", H, "hex_digit(shift_right(Word64(byte_value), 4))", "hex_digit(shift_right(Word64(byte_value), 3))",
     "high nibble shifted by 3", K),
    ("HX5", H, "    HEX_LETTER_GAP = 39\n", "    HEX_LETTER_GAP = 7\n", "uppercase gap (constant)", K),
    ("HX6", H, "            return List(glyph)\n", "            return List(glyph, glyph)\n", "two glyphs per digit (pinned)", K),
]
