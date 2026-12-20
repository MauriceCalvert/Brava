"""NetMontgomery ring-setup mutants (finding #2220) for tools/mutate_tls_crypto.py
(checker: check_montgomery.py)."""
M = "standard_source/NetMontgomery/net_montgomery.brava"
P = "standard_source/NetP256/net_p256.brava"
FILES = [M, P]
K = "check_montgomery.py"
MUTANTS = [
    ("MG1", M, "            for _ in 1..LIMB_BITS\n", "            for _ in 1..LIMB_BITS - 1\n",
     "31 doublings to R mod n (pinned)", K),
    ("MG2", M, "mont_one[width] = ONE", "mont_one[1] = ONE", "setup starts from one, not 2^(32 (w - 1))", K),
    ("MG3", M, "Byte(shift_right(radix_bits, OCTET_BITS))", "Byte(shift_right(radix_bits, OCTET_BITS - 1))",
     "high exponent octet shifted by 7", K),
    ("MG4", M, "low_word(Word64(LIMB_RADIX + 2 - low_product))", "low_word(Word64(LIMB_RADIX + 3 - low_product))",
     "Newton correction 2 -> 3", K),
    ("MG5", M, "INVERSE_REFINEMENTS = 5", "INVERSE_REFINEMENTS = 4", "four Newton refinements", K),
    ("MG6", M, "Word64(width * LIMB_BITS)", "Word64(width * LIMB_BYTES)", "squared radix exponent 4 w", K),
    ("MG7", M, "shift_right(octet, OCTET_BITS - 1 - i)", "shift_right(octet, OCTET_BITS - 2 - i)",
     "power_words reads the wrong exponent bit", K),
    ("MG8", M, "words: List(ModWord) = decode_words(value, ring.width)\n            mutable borrow: CarryBit = 0\n"
     "            _ = subtract_words(words, ring.modulus, ring.width, mutable borrow)\n            if borrow == 0",
     "words: List(ModWord) = decode_words(value, ring.width)\n            mutable borrow: CarryBit = 0\n"
     "            _ = subtract_words(words, ring.modulus, ring.width, mutable borrow)\n            if borrow == 1",
     "from_bytes accepts values at or above n (pinned)", K),
    ("MG9", M, "            one = mont_unit\n", "            one = rr\n", "constructor stores rr as one", K),
    ("MG10", M, "two: List(ModWord) = add_mod(mont_one, mont_one, words, width)",
     "two: List(ModWord) = mont_one", "residue of one used as the residue of two (pinned)", K),
]
