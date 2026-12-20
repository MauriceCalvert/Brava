"""SHA-512 mutants for tools/mutate_tls_crypto.py (checker: check_sha512.py)."""
H = "standard_source/Hash/hash.brava"
FILES = [H]
C = "check_sha512.py"
MUTANTS = [
    ("S512-1", H, "rotr_64(x15, 8)", "rotr_64(x15, 9)", "SHA-512 sigma0 rotation 8 -> 9", C),
    ("S512-2", H, "Word64(0x428A_2F98_D728_AE22)", "Word64(0x428A_2F98_D728_AE23)", "K[0] off by one", C),
    ("S512-3", H, "mutable h0: Word64 = 0x6A09_E667_F3BC_C908", "mutable h0: Word64 = 0x6A09_E667_F3BC_C909",
     "H0[0] off by one", C),
    ("S512-4", H, "back: Rotation64 = 64 - n", "back: Rotation64 = 63 - n", "rotr_64 back amount 64 - n -> 63 - n", C),
    ("S512-5", H, "Word64(data_count) + 144, 7", "Word64(data_count) + 136, 7", "block count rounding 144 -> 136", C),
    ("S512-6", H, "shift_right(word_value, 40)", "shift_right(word_value, 41)", "words_64_bytes octet shift 40 -> 41", C),
    ("S512-7", H, "carry: Word64 = bit_and(shift_right(low, 32), Word64(1))",
     "carry: Word64 = bit_and(shift_right(low, 32), Word64(0))", "add_64 drops every carry", C),
    ("S512-8", H, "return Digest(bytes = sha_512_bytes(data))", "return Digest(bytes = sha_256_bytes(data))",
     "sha_512 wraps the SHA-256 bytes (pinned)", C),
    ("S512-9", H, "for t in 17..80\n                x15: Word64 = word_at(schedule, t - 15)",
     "for t in 17..79\n                x15: Word64 = word_at(schedule, t - 15)", "schedule loop one word short (pinned)", C),
]
