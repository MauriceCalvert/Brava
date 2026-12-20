"""AES and AES-GCM mutants for tools/mutate_tls_crypto.py (checker: check_aes_gcm.py)."""
A = "standard_source/AesCore/aes_core.brava"
G = "standard_source/AesGcmCore/aes_gcm_core.brava"
T = "standard_source/NetTlsProtection/net_tls_protection.brava"
FILES = [A, G, T]
C = "check_aes_gcm.py"
MUTANTS = [
    ("AE1", A, "AES_AFFINE_CONSTANT: Byte = 0x63", "AES_AFFINE_CONSTANT: Byte = 0x62", "S-box affine constant 0x63 -> 0x62", C),
    ("AE2", A, "AES_REDUCTION: Word64 = 0x1B", "AES_REDUCTION: Word64 = 0x1D", "multiply_by_x reduction 0x1B -> 0x1D", C),
    ("AE3", A, "bit_and(Byte(column + row), Byte(3))", "bit_and(Byte(column + row + 1), Byte(3))",
     "ShiftRows source column off by one", C),
    ("AE4", A, "mix_byte(bottom, top, parity)", "mix_byte(bottom, upper_middle, parity)", "MixColumns last row reads the wrong neighbour", C),
    ("AE5", A, "bit_xor(substitute(previous[FINAL_WORD_START + 1]), round_constant)",
     "bit_xor(substitute(previous[FINAL_WORD_START + 2]), round_constant)", "key schedule RotWord rotation wrong", C),
    ("AE6", A, "previous: List(Byte) = key\n            constant: Byte = 1", "previous: List(Byte) = key\n            constant: Byte = 2",
     "AES-128 Rcon starts at 2 (pinned)", C),
    ("AE7", A, "if round < count(secret_schedule)", "if round <= count(secret_schedule)",
     "MixColumns in the last round (pinned)", C),
    ("AE8", A, "HIGH_BIT = BYTE_BITS - 1", "HIGH_BIT = BYTE_BITS - 2", "S-box inverse x^126 not x^254; xtime shift 6", C),
    ("AE9", A, "bit_xor(state[index], key_octet_at(key, index))", "bit_xor(state[index], key_octet_at(key, index + 1))",
     "AddRoundKey reads the next key octet", C),
    ("GC1", G, "GCM_REDUCTION: Word64 = 0xE100_0000_0000_0000", "GCM_REDUCTION: Word64 = 0xE180_0000_0000_0000",
     "GHASH reduction constant", C),
    ("GC2", G, "PAYLOAD_COUNTER_START: GcmCounter = 2", "PAYLOAD_COUNTER_START: GcmCounter = 1",
     "payload counter starts at J0 (1) not inc32(J0) (2)", C),
    ("GC3", G, "high = Word64(count(associated) * OCTET_BITS)", "high = Word64(count(ciphertext) * OCTET_BITS)",
     "length block len(A) replaced by len(C)", C),
    ("GC4", G, "if not constant_time_equal(Digest(bytes = supplied), Digest(bytes = tag))",
     "if constant_time_equal(Digest(bytes = supplied), Digest(bytes = tag))", "open_record tag test inverted (pinned)", C),
    ("GC5", G, "count(sealed) < GCM_TAG_BYTES", "count(sealed) <= GCM_TAG_BYTES", "open_record length guard (pinned)", C),
    ("GC6", G, "TAG_COUNTER: GcmCounter = 1", "TAG_COUNTER: GcmCounter = 2", "tag mask from counter 2", C),
    ("GC7", G, "Word64(0x00FF_FFFF_FFFF_FFFF)", "Word64(0x007F_FFFF_FFFF_FFFF)", "read_word keeps one bit too few", C),
    ("GC8", G, "                bits = input.low", "                bits = input.high",
     "multiply_block second half reads the high word (pinned)", C),
    ("GC9", G, "count(plaintext) > MAX_LENGTH - GCM_TAG_BYTES", "count(plaintext) >= MAX_LENGTH - GCM_TAG_BYTES",
     "seal plaintext bound (pinned)", C),
    ("GC10", T, "return AesGcmCore.seal(keys.aes, nonce, inner, header)", "return AesGcmCore.seal(keys.aes, nonce, header, inner)",
     "TLS protect swaps payload and header (pinned)", C),
    ("GC11", T, "key: @AesKey = aes128_key(material.key)", "key: @AesKey = aes256_key(material.key)",
     "TLS Aes128Gcm builds an AES-256 key (pinned)", C),
]
