"""Net wire codec mutants for tools/mutate_tls_crypto.py (checker: check_net_codecs.py, #1986, #2233)."""
D = "standard_source/NetDns/net_dns.brava"
A = "standard_source/NetAddress/net_address.brava"
B = "standard_source/NetHttpBody/net_http_body.brava"
R = "standard_source/NetHttpResponse/net_http_response.brava"
L = "standard_source/NetHttpLimits/net_http_limits.brava"
C = "standard_source/Collections/collections_list.brava"
S = "docs/spec/17_library.md"
FILES = [D, A, B, R, L, C, S]
K = "check_net_codecs.py"
MUTANTS = [
    ("NC1", D, "* IP_OCTET_BASE + low + 1)", "* IP_OCTET_BASE + low)", "pointer target off by one", K),
    ("NC2", D, "type PointerHops is 0..16\n", "type PointerHops is 0..17\n", "17 pointer hops (constant)", K),
    ("NC3", D, "    MAX_LABEL_OCTETS = 63\n", "    MAX_LABEL_OCTETS = 64\n", "64-octet labels (constant)", K),
    ("NC4", D, "if target < QUESTION_OFFSET or target >= at", "if target < QUESTION_OFFSET or target > at",
     "pointer to itself (pinned)", K),
    ("NC5", D, "hops = hops + 1\n", "hops = hops\n", "hops not counted (pinned)", K),
    ("NC6", D, "    HEADER_BYTES = 12\n", "    HEADER_BYTES = 11\n", "pointer into the header (constant)", K),
    ("NC7", D, "type ExpandedLength is 1..255\n", "type ExpandedLength is 1..256\n", "256-octet names (constant)", K),
    ("NC8", B, "HttpBodyCount'try(size * HEX_RADIX + digit)", "HttpBodyCount'try(size * HEX_RADIX - digit)",
     "chunk digit subtracted", K),
    ("NC9", L, "MAX_HTTP_CHUNK_SIZE_DIGITS = 16\n", "MAX_HTTP_CHUNK_SIZE_DIGITS = 17\n", "17 chunk digits (constant)", K),
    ("NC10", L, "MAX_HTTP_BODY_BYTES = 64 * 1024 * 1024\n", "MAX_HTTP_BODY_BYTES = 65 * 1024 * 1024\n",
     "body limit 65 MiB (constant)", K),
    ("NC11", B, "UPPER_F: Byte = 0x46", "UPPER_F: Byte = 0x47", "'G' read as a digit (constant)", K),
    ("NC12", B, "return HexDigit(octet - LOWER_A + FIRST_HEX_LETTER)", "return HexDigit(octet - UPPER_A + FIRST_HEX_LETTER)",
     "lower-case letters from 'A' (pinned)", K),
    ("NC13", B, "if extension_bytes > MAX_HTTP_CHUNK_EXTENSION_BYTES", "if extension_bytes >= MAX_HTTP_CHUNK_EXTENSION_BYTES",
     "extension bound (pinned)", K),
    ("NC14", B, "through: @Cursor = Cursor'try(cursor + size - 1)", "through: @Cursor = Cursor'try(cursor + size)",
     "payload copies one octet too many", K),
    ("NC15", B, "next_remaining: @HttpBodyCount = HttpBodyCount'try(remaining - size)",
     "next_remaining: @HttpBodyCount = HttpBodyCount'try(remaining - size + 1)", "remaining not decreased", K),
    ("NC16", B, "next_total: @HttpBodyCount = HttpBodyCount'try(total + size)",
     "next_total: @HttpBodyCount = HttpBodyCount'try(total)", "payload not accounted", K),
    ("NC17", B, "if total + remaining > HttpBodyCount'last", "if total > HttpBodyCount'last",
     "chunk header ignores its size (pinned)", K),
    ("NC18", R, "HttpBodyCount'try(size * DECIMAL_RADIX + Discrete.code(digit) - ZERO)",
     "HttpBodyCount'try(size * DECIMAL_RADIX + Discrete.code(digit) - NINE)", "Content-Length digit from '9'", K),
    ("NC19", R, "    DECIMAL_RADIX: Byte = 10\n", "    DECIMAL_RADIX: Byte = 16\n", "Content-Length read as hex (constant)", K),
    ("NC20", R, '    DIGITS: String = "0123456789"\n', '    DIGITS: String = "012345678"\n', "'9' not a digit (constant)", K),
    ("NC21", R, 'if char <> "0" or count(normalized) <> 0', 'if char <> "0"', "zeros dropped everywhere (pinned)", K),
    # #2233: line assembly, trailers, the end of read_body, DNS records and sections.
    ("NC22", B, "    CR: Byte = 0x0D\n", "    CR: Byte = 0x0C\n", "CR read as form feed (constant)", K),
    ("NC23", B, "if octet == LF\n                                    return BodyMalformed", "if octet == CR\n                                    return BodyMalformed",
     "bare LF accepted into the line (pinned)", K),
    ("NC24", B, "if octet <> LF\n                                return BodyMalformed", "if octet == CR\n                                return BodyMalformed",
     "CR followed by any octet ends the line (pinned)", K),
    ("NC25", B, "if count(line) == MAX_CHUNK_LINE_BYTES", "if count(line) > MAX_CHUNK_LINE_BYTES",
     "chunk-size line one octet long (pinned)", K),
    ("NC26", L, "MAX_HTTP_TRAILER_FIELDS = 64\n", "MAX_HTTP_TRAILER_FIELDS = 65\n", "65 trailer fields (constant)", K),
    ("NC27", B, 'name == "transfer-encoding" or ', "", "Transfer-Encoding allowed as a trailer (pinned)", K),
    ("NC28", B, "if not field? or forbidden_trailer(field.name)", "if not field?",
     "forbidden trailers accepted (pinned)", K),
    ("NC29", B, "if stage == Complete or (stage == ClosePayload and eof)", "if stage == Complete or eof",
     "truncated body returned as ready (pinned)", K),
    ("NC30", L, "MAX_HTTP_HEAD_BYTES = 64 * 1024\n", "MAX_HTTP_HEAD_BYTES = 65 * 1024\n", "metadata limit 65 KiB (constant)", K),
    ("NC31", D, "    MAX_SECTION_RECORDS = 64\n", "    MAX_SECTION_RECORDS = 65\n", "65 records per section (constant)", K),
    ("NC32", D, "answer_count > MAX_SECTION_RECORDS or authority_count", "answer_count > MAX_SECTION_RECORDS + 1 or authority_count",
     "answer count bound (pinned)", K),
    ("NC33", D, "    RR_TRAILER_BYTES = 10\n", "    RR_TRAILER_BYTES = 9\n", "record trailer 9 octets (constant)", K),
    ("NC34", D, "if alias.after <> later", "if alias.after > later", "CNAME target short of its RDATA (pinned)", K),
    ("NC35", A, "    IPV6_OCTETS = 16\n", "    IPV6_OCTETS = 15\n", "15-octet AAAA (constant)", K),
    ("NC36", D, "if extra_section.after <> size + 1", "if extra_section.after > size + 1",
     "trailing octets after the sections (pinned)", K),
    ("NC37", D, "return DnsWord(high * IP_OCTET_BASE + low)", "return DnsWord(low * IP_OCTET_BASE + high)",
     "little-endian word (pinned)", K),
]
