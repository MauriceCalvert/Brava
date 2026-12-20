"""NetTlsProtection (both cipher branches), record_material, chacha20_key and
record_nonce mutants for tools/mutate_tls_crypto.py (checker: check_tls_protection.py)."""
P = "standard_source/NetTlsProtection/net_tls_protection.brava"
K = "standard_source/NetTlsKeys/net_tls_keys.brava"
R = "standard_source/NetTlsRecord/net_tls_record.brava"
C = "standard_source/NetChacha20/net_chacha_20.brava"
FILES = [P, K, R, C]
X = "check_tls_protection.py"
MUTANTS = [
    ("TP1", P, "return NetChachaAead.seal_record(keys.chacha, nonce, inner, header)",
     "return NetChachaAead.open_record(keys.chacha, nonce, inner, header)", "ChaCha protect opens (pinned)", X),
    ("TP2", P, "return NetChachaAead.seal_record(keys.chacha, nonce, inner, header)",
     "return NetChachaAead.seal_record(keys.chacha, header, inner, nonce)", "ChaCha protect swaps nonce and header (pinned)", X),
    ("TP3", P, "return NetChachaAead.open_record(keys.chacha, nonce, sealed, header)",
     "return NetChachaAead.open_record(keys.chacha, nonce, header, sealed)", "ChaCha authenticate swaps payload and header (pinned)", X),
    ("TP4", P, "key: @Chacha20Key = chacha20_key(material.key)", "key: @Chacha20Key = chacha20_key(material.iv)",
     "ChaCha key from the IV (pinned)", X),
    ("TP5", P, "                    key: @Chacha20Key = chacha20_key(material.key)",
     "                    key: @AesKey = aes128_key(material.key)", "Chacha branch builds an AES key (pinned)", X),
    ("TP6", P, "return RecordProtector(ChachaKey(chacha = key), traffic, cipher, material.iv, FIRST_SEQUENCE)",
     "return RecordProtector(ChachaKey(chacha = key), traffic, Aes128Gcm, material.iv, FIRST_SEQUENCE)",
     "Chacha protector records the AES suite (pinned)", X),
    ("TP7", P, "protected: @List(Byte) = protect(session.keys, nonce, inner, header)",
     "protected: @List(Byte) = protect(session.keys, nonce, header, inner)", "protect_record swaps payload and header (pinned)", X),
    ("TK1", K, "CHACHA20_KEY_BYTES: KeyOutputLength = 32", "CHACHA20_KEY_BYTES: KeyOutputLength = 16",
     "record_material asks for a 16-octet ChaCha key", X),
    ("TK2", K, "TLS_RECORD_IV_BYTES: KeyOutputLength = 12", "TLS_RECORD_IV_BYTES: KeyOutputLength = 8",
     "record IV of 8 octets", X),
    ("TK3", K, "            key_bytes = CHACHA20_KEY_BYTES\n", "            key_bytes = AES128_KEY_BYTES\n",
     "ChaCha key length from the AES constant (pinned)", X),
    ("TC1", C, "CHACHA20_KEY_BYTES = 32", "CHACHA20_KEY_BYTES = 31", "chacha20_key accepts 31 octets", X),
    ("TC2", C, "            material = bytes\n", "            material = reverse(bytes)\n",
     "Chacha20Key constructor stores something else", X),
    ("TC3", C, "            material: List(Byte) = key.material\n", "            material: List(Byte) = nonce\n",
     "keystream_block ignores the key", X),
    ("TR1", R, "    OCTET_BITS: Word64BitCount = 8", "    OCTET_BITS: Word64BitCount = 7", "record_nonce shifts by 7", X),
    ("TR2", R, "    SEQUENCE_BYTES = 8", "    SEQUENCE_BYTES = 7", "record_nonce XORs 7 sequence octets", X),
    ("TR3", R, "    OCTET_MASK: Word64 = 255", "    OCTET_MASK: Word64 = 127", "record_nonce masks 7 bits", X),
    ("TR4", R, "suffix = prepend(suffix, bit_xor(iv_octet, Byte(low)))", "suffix = append(suffix, bit_xor(iv_octet, Byte(low)))",
     "record_nonce little-endian sequence (pinned)", X),
    ("TR5", R, "position: @ElementCount = ElementCount'try(NONCE_BYTES - i + 1)",
     "position: @ElementCount = ElementCount'try(NONCE_BYTES - i)", "record_nonce XORs the wrong IV octet (pinned)", X),
]
