"""NetRsa mutants for tools/mutate_tls_crypto.py (checker: check_rsa.py)."""
R = "standard_source/NetRsa/net_rsa.brava"
FILES = [R]
K = "check_rsa.py"
MUTANTS = [
    ("RS1", R, "    MAX_EXPONENT_OCTETS = 4\n", "    MAX_EXPONENT_OCTETS = 1_024\n", "exponent bound lifted", K),
    ("RS2", R, "if count(exponent) > MAX_EXPONENT_OCTETS", "if count(exponent) > MAX_EXPONENT_OCTETS + 1",
     "exponent bound 2^40 (pinned)", K),
    ("RS3", R, "    MIN_RSA_BITS = 2_048\n", "    MIN_RSA_BITS = 1_024\n", "1024-bit floor", K),
    ("RS4", R, "if modulus_bits < MIN_RSA_BITS", "if modulus_bits < MIN_RSA_BITS - 1", "2047-bit floor (pinned)", K),
    ("RS5", R, "0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x01, 0x05, 0x00, 0x04, 0x20)",
     "0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x03, 0x05, 0x00, 0x04, 0x20)", "SHA-512 DigestInfo OID", K),
    ("RS6", R, "Byte(Math.remainder(OCTET_BITS - Math.remainder(em_bits, OCTET_BITS), OCTET_BITS))",
     "Byte(Math.remainder(OCTET_BITS + 1 - Math.remainder(em_bits, OCTET_BITS), OCTET_BITS))",
     "one discarded bit too many", K),
    ("RS7", R, "Byte(bit_and(shift_right(counter, OCTET_BITS * 3), OCTET_MASK))",
     "Byte(bit_and(shift_right(counter, OCTET_BITS * 2), OCTET_MASK))", "MGF1 counter octet 0 from bits 16..23", K),
    ("RS8", R, "ElementCount(Math.quotient(size + SHA256_BYTES - 1, SHA256_BYTES))",
     "ElementCount(Math.quotient(size + SHA256_BYTES - 2, SHA256_BYTES))", "MGF1 one block short", K),
    ("RS9", R, "elsif i == padding_size + 1", "elsif i == padding_size + 2", "PSS 0x01 separator one octet late (pinned)", K),
    ("RS10", R, "return RsaBits((octets - 1) * OCTET_BITS + high_bits)",
     "return RsaBits(octets * OCTET_BITS + high_bits - OCTET_BITS - 1)", "bit length one short", K),
    ("RS11", R, "    PSS_TRAILER: Byte = 0xBC\n", "    PSS_TRAILER: Byte = 0xCC\n", "PSS trailer 0xCC", K),
]
