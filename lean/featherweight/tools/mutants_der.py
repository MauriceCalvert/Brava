"""NetDer mutants for tools/mutate_tls_crypto.py (checker: check_der.py)."""
D = "standard_source/NetDer/net_der.brava"
R = "standard_source/NetRsa/net_rsa.brava"
P = "standard_source/NetP256/net_p256.brava"
L = "standard_source/Collections/collections_list.brava"
S = "docs/spec/17_library.md"
FILES = [D, R, P, L, S]
K = "check_der.py"
MUTANTS = [
    ("DR1", D, "    SHORT_LENGTH_LIMIT = 128\n", "    SHORT_LENGTH_LIMIT = 127\n", "short form up to 126", K),
    ("DR2", D, "if length < SHORT_LENGTH_LIMIT", "if length <= SHORT_LENGTH_LIMIT",
     "long form of 128 rejected (pinned)", K),
    ("DR3", D, "(cursor == start + 1 and octet == 0)", "(cursor == start + 2 and octet == 0)",
     "leading zero length octet accepted (pinned)", K),
    ("DR4", D, "    LONG_LENGTH_MAX_OCTETS = 4\n", "    LONG_LENGTH_MAX_OCTETS = 8\n", "eight length octets", K),
    ("DR5", D, "    CONSTRUCTED_BIT: Byte = 0x20\n", "    CONSTRUCTED_BIT: Byte = 0x40\n", "constructed bit 7", K),
    ("DR6", D, "    TAG_SEQUENCE: DerTagNumber = 16\n", "    TAG_SEQUENCE: DerTagNumber = 17\n", "SEQUENCE read as SET", K),
    ("DR7", D, "    TAG_INTEGER: DerTagNumber = 2\n", "    TAG_INTEGER: DerTagNumber = 3\n", "INTEGER read as BIT STRING", K),
    ("DR8", D, "if item? and item.after == bound", "if item? and item.after <= bound",
     "trailing data accepted (pinned)", K),
    ("DR9", D, "if not second? or second < CONTINUATION_BIT", "if not second? or second > CONTINUATION_BIT",
     "non-minimal INTEGER accepted (pinned)", K),
    ("DR10", D, "if not first? or first >= CONTINUATION_BIT", "if not first?", "negative INTEGER accepted (pinned)", K),
    ("DR11", D, "    LENGTH_RADIX = 256\n", "    LENGTH_RADIX = 128\n", "length octets base 128", K),
    ("DR12", D, "tag * TAG_RADIX + bit_and(octet, LOW_SEVEN_MASK)", "tag * TAG_RADIX + octet",
     "tag continuation bit kept", K),
    ("DR13", D, "length * LENGTH_RADIX + octet", "length * LENGTH_RADIX + octet + 1", "length off by one per octet", K),
    ("DR14", D, "shift_right(octet, CLASS_SHIFT)", "shift_right(octet, CLASS_SHIFT + 1)", "class from bits 8-7 shifted", K),
    ("DR15", D, "constructed = bit_and(initial, CONSTRUCTED_BIT) <> 0", "constructed = bit_and(initial, LOW_TAG_MASK) <> 0",
     "constructed flag from the tag bits", K),
    ("DR16", D, "if size.length > limit - size.after", "if size.length > limit - size.after + 1",
     "content one past the limit (pinned)", K),
    ("DR17", D, "    EOC_TAG: DerTagNumber = 0\n", "    EOC_TAG: DerTagNumber = 2\n", "INTEGER refused as end-of-contents", K),
    ("DR18", D, "return right(bytes, count(bytes) - 1)", "return bytes", "sign octet kept (pinned)", K),
    ("DR19", D, "if width == 0 or width > LONG_LENGTH_MAX_OCTETS or width > limit - cursor",
     "if width > LONG_LENGTH_MAX_OCTETS or width > limit - cursor", "indefinite length accepted (pinned)", K),
    ("DR20", D, "                if tag < HIGH_TAG_FORM\n", "                if tag < TAG_SEQUENCE\n",
     "high tag form below 31 accepted (pinned)", K),
    ("DR21", D, "    type DerTagNumber is 0..4_294_967_295\n", "    type DerTagNumber is 0..65_535\n",
     "16-bit tag numbers", K),
    ("DR22", D, "    type DerCursor is 1..MAX_LENGTH + 1\n", "    type DerCursor is 1..MAX_LENGTH\n",
     "cursor range one short", K),
    ("DR23", R, "if count(members) <> RSAPUBLICKEY_FIELDS", "if count(members) < RSAPUBLICKEY_FIELDS",
     "extra RSAPublicKey members accepted (pinned)", K),
    ("DR24", P, "    ECDSA_COMPONENTS = 2\n", "    ECDSA_COMPONENTS = 3\n", "three ECDSA components", K),
    ("DR25", P, "raw_s: @List(Byte) = unsigned_integer(signature, parts[ECDSA_COMPONENTS])",
     "raw_s: @List(Byte) = unsigned_integer(signature, parts[1])", "s read from the r member (pinned)", K),
    ("DR26", L, "    type ElementCount is 0..MAX_LENGTH\n", "    type ElementCount is 0..MAX_LENGTH + 1\n",
     "element count range", K),
    ("DR27", S, "`MAX_LENGTH = 2 ** 32`", "`MAX_LENGTH = 2 ** 31`", "MAX_LENGTH 2^31", K),
    ("DR28", D, "if width == 0 or width > LONG_LENGTH_MAX_OCTETS or width > limit - cursor",
     "if width == 0 or width > LONG_LENGTH_MAX_OCTETS + 1 or width > limit - cursor",
     "five length octets accepted (pinned, #2233)", K),
]
