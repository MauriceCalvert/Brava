"""Check the Net wire codec bounds against NetCrypto/NetCodecImpl.lean (#1986).

The checker reads the Brava sources of the transcribed functions and
regions, requires their statements to be the pinned ones (a statement whose
arithmetic is translated is pinned by its left-hand side only), checks every
constant and range bound the model uses, translates the arithmetic of the
pointer target, the chunk-size and Content-Length digit steps and the
payload-branch cursor and count updates into Lean, and writes
NetCrypto/NetCodecSource.lean stating that each translation and each
constant is the model's (`rfl`).

Transcribed:
  NetDns.decode_name                       (whole body)
  NetHttpBody.hex_value, decode_chunk_size (whole bodies)
  NetHttpBody.read_body                    (the payload branch and the
                                            ChunkSizeValid branch)
  NetHttpResponse.length_digits            (whole body)
  NetHttpResponse.choose_frame             (the Content-Length loop)
  NetHttpBody.read_body                    (the delimiter, line and trailer
                                            branches and the end, #2233)
  NetHttpBody.forbidden_trailer            (whole body, #2233)
  NetDns.read_word, decode_record,
         decode_section                    (whole bodies, #2233)
  NetDns.decode_reply                      (the section counts on, #2233)

Usage (from lean/featherweight):
  python tools/check_net_codecs.py ../.. NetCrypto/NetCodecSource.lean [--compare]
"""
import re
import sys
from pathlib import Path

from check_p256_core import body, require, statements

DNS = "standard_source/NetDns/net_dns.brava"
ADDRESS = "standard_source/NetAddress/net_address.brava"
BODY = "standard_source/NetHttpBody/net_http_body.brava"
RESPONSE = "standard_source/NetHttpResponse/net_http_response.brava"
LIMITS = "standard_source/NetHttpLimits/net_http_limits.brava"
LIST = "standard_source/Collections/collections_list.brava"
SPEC = "docs/spec/17_library.md"
FILES = [DNS, ADDRESS, BODY, RESPONSE, LIMITS, LIST, SPEC]

PINNED = {
    (DNS, "decode_name"): [
        "size: ElementCount = count(packet)",
        "offset: @Offset = Offset'try(start)",
        "bound: @Offset = Offset'try(size + 1)",
        "if not offset? or not bound? or start > size",
        "return NONE",
        "end if",
        'name: String = ""',
        "at: Offset = offset",
        "resume: @Offset = NONE",
        "pointer_ceiling: Offset = bound",
        "hops: PointerHops = 0",
        "expanded: ExpandedLength = ExpandedLength'first",
        "while at <= size",
        "octet: @Byte = get(packet, at)",
        "if not octet?",
        "return NONE",
        "end if",
        "tag: Byte = octet",
        "if tag == IP_ZERO_OCTET",
        "if resume?",
        "return WireName(name = name, after = resume)",
        "end if",
        "after: @Offset = Offset'try(at + 1)",
        "if not after?",
        "return NONE",
        "end if",
        "return WireName(name = name, after = after)",
        "end if",
        "if tag >= POINTER_OCTET_START",
        "if at >= size or at >= pointer_ceiling or hops == PointerHops'last",
        "return NONE",
        "end if",
        "low: @Byte = get(packet, ElementCount(at + 1))",
        "if not low?",
        "return NONE",
        "end if",
        "~target: Offset = ",
        "if target < QUESTION_OFFSET or target >= at",
        "return NONE",
        "end if",
        "if not resume?",
        "resume = Offset'try(at + DNS_WORD_OCTETS)",
        "if not resume?",
        "return NONE",
        "end if",
        "end if",
        "hops = hops + 1",
        "pointer_ceiling = at",
        "at = target",
        "else",
        "if tag > MAX_LABEL_OCTETS or at + tag > size or expanded + tag + 1 > ExpandedLength'last",
        "return NONE",
        "end if",
        "if count(name) > 0",
        'name = name & "."',
        "end if",
        "for relative in Byte(1)..tag",
        "position: @ElementCount = ElementCount'try(at + relative)",
        "if not position?",
        "return NONE",
        "end if",
        "member: @Byte = get(packet, position)",
        "if not member?",
        "return NONE",
        "end if",
        "name = name & dns_character(member)",
        "end for",
        "next_length: @ExpandedLength = ExpandedLength'try(expanded + tag + 1)",
        "next_offset: @Offset = Offset'try(at + tag + 1)",
        "if not next_length? or not next_offset?",
        "return NONE",
        "end if",
        "expanded = next_length",
        "at = next_offset",
        "end if",
        "end while",
        "return NONE",
    ],
    (BODY, "hex_value"): [
        "if octet >= ZERO and octet <= NINE",
        "return HexDigit(octet - ZERO)",
        "end if",
        "if octet >= UPPER_A and octet <= UPPER_F",
        "return HexDigit(octet - UPPER_A + FIRST_HEX_LETTER)",
        "end if",
        "if octet >= LOWER_A and octet <= LOWER_F",
        "return HexDigit(octet - LOWER_A + FIRST_HEX_LETTER)",
        "end if",
        "return NONE",
    ],
    (BODY, "decode_chunk_size"): [
        "size: HttpBodyCount = 0",
        "digit_count: ChunkDigits = 0",
        "excessive: Boolean = FALSE",
        "for octet in line",
        "digit: @HexDigit = hex_value(octet)",
        "exit when not digit?",
        "if digit_count == ChunkDigits'last",
        "return ChunkSizeExcessive",
        "end if",
        "digit_count = ChunkDigits(digit_count + 1)",
        "~next: @HttpBodyCount = ",
        "if next?",
        "size = next",
        "else",
        "excessive = TRUE",
        "end if",
        "end for",
        "extension_bytes: @ElementCount = ElementCount'try(count(line) - digit_count)",
        "if not extension_bytes?",
        "return ChunkSizeInvalid",
        "end if",
        "if extension_bytes > MAX_HTTP_CHUNK_EXTENSION_BYTES",
        "return ChunkSizeExcessive",
        "end if",
        "if digit_count == 0 or not valid_extensions(right(line, extension_bytes))",
        "return ChunkSizeInvalid",
        "end if",
        "if excessive",
        "return ChunkSizeExcessive",
        "end if",
        "return ChunkSizeValid(size = size)",
    ],
    (RESPONSE, "length_digits"): [
        "if count(value) == 0",
        "return NONE",
        "end if",
        'normalized: String = ""',
        "for glyph in value",
        'char: String = "" & glyph',
        "if not includes(DIGITS, char)",
        "return NONE",
        "end if",
        'if char <> "0" or count(normalized) <> 0',
        "normalized = normalized & char",
        "end if",
        "end for",
        "if count(normalized) == 0",
        'return "0"',
        "end if",
        "return normalized",
    ],
    (DNS, "read_word"): [
        "first: @ElementCount = ElementCount'try(start)",
        "if not first? or first == 0",
        "return NONE",
        "end if",
        "next: @ElementCount = ElementCount'try(first + 1)",
        "if not next?",
        "return NONE",
        "end if",
        "high: @Byte = get(packet, first)",
        "low: @Byte = get(packet, next)",
        "if not high? or not low?",
        "return NONE",
        "end if",
        "return DnsWord(high * IP_OCTET_BASE + low)",
    ],
    (DNS, "decode_record"): [
        "decoded: @WireName = decode_name(packet, start)",
        "if not decoded?",
        "return NONE",
        "end if",
        "owner: WireName = decoded",
        "size: ElementCount = count(packet)",
        "if owner.after + RR_TRAILER_BYTES - 1 > count(packet)",
        "return NONE",
        "end if",
        "code: @DnsWord = read_word(packet, owner.after)",
        "record_class: @DnsWord = read_word(packet, owner.after + DNS_WORD_OCTETS)",
        "length: @DnsWord = read_word(packet, owner.after + RR_LENGTH_OFFSET)",
        "if not code? or not record_class? or not length?",
        "return NONE",
        "end if",
        "data: @Offset = Offset'try(owner.after + RR_TRAILER_BYTES)",
        "if not data? or data + length - 1 > size",
        "return NONE",
        "end if",
        "later: @Offset = Offset'try(data + length)",
        "if not later?",
        "return NONE",
        "end if",
        "if (not keep_address) or record_class <> INTERNET_CLASS",
        "return WireRecord(record = NONE, after = later)",
        "end if",
        "if code == RECORD_CNAME",
        "target: @WireName = decode_name(packet, data)",
        "if not target?",
        "return NONE",
        "end if",
        "alias: WireName = target",
        "if alias.after <> later",
        "return NONE",
        "end if",
        "return WireRecord(record = AliasRecord(owner = owner.name, target = alias.name), after = later)",
        "end if",
        "if code == RECORD_A or code == RECORD_AAAA",
        "if (code == RECORD_A and length <> IPV4_OCTETS) or (code == RECORD_AAAA and length <> IPV6_OCTETS)",
        "return NONE",
        "end if",
        "octets: List(Byte) = List()",
        "octet_count: DnsWord = length",
        "for relative in DnsWord(1)..octet_count",
        "position: @ElementCount = ElementCount'try(data + relative - 1)",
        "if not position?",
        "return NONE",
        "end if",
        "member: @Byte = get(packet, position)",
        "if not member?",
        "return NONE",
        "end if",
        "octets = append(octets, member)",
        "end for",
        "address: @SocketIp = from_network_octets(octets)",
        "if not address?",
        "return NONE",
        "end if",
        "return WireRecord(record = AddressRecord(owner = owner.name, address = address), after = later)",
        "end if",
        "return WireRecord(record = NONE, after = later)",
    ],
    (DNS, "decode_section"): [
        "offset: @Offset = Offset'try(start)",
        "if not offset?",
        "return NONE",
        "end if",
        "records: List(DnsRecord) = List()",
        "at: Offset = offset",
        "for index in 1..amount",
        "decoded: @WireRecord = decode_record(packet, at, keep_addresses)",
        "if not decoded?",
        "return NONE",
        "end if",
        "wire: WireRecord = decoded",
        "answer: @DnsRecord = wire.record",
        "if answer?",
        "records = append(records, answer)",
        "end if",
        "at = wire.after",
        "end for",
        "return WireSection(records = records, after = at)",
    ],
    (BODY, "forbidden_trailer"): [
        'return name == "content-length" or name == "transfer-encoding" or name == "host" or',
        'name == "connection" or name == "trailer" or name == "upgrade"',
    ],
}

# Regions inside a function: (file, function, first statement, last statement, pinned list).
REGIONS = [
    (BODY, "read_body", "when FixedPayload | ClosePayload | ChunkPayload", "when ChunkDataCr | ChunkDataLf", [
        "when FixedPayload | ClosePayload | ChunkPayload",
        "~available: Cursor = ",
        "wanted: @HttpBodyCount = HttpBodyCount'try(available)",
        "if stage <> ClosePayload and available >= remaining",
        "wanted = remaining",
        "end if",
        "if not wanted?",
        "return BodyLimitExceeded",
        "end if",
        "size: HttpBodyCount = wanted",
        "~next_total: @HttpBodyCount = ",
        "if not next_total?",
        "return BodyLimitExceeded",
        "end if",
        "total = next_total",
        "~through: @Cursor = ",
        "if not through?",
        "return BodyMalformed",
        "end if",
        "last: Cursor = through",
        "if last < cursor or last > count(input)",
        "return BodyMalformed",
        "end if",
        "output = output & slice(input, cursor..last)",
        "cursor = Cursor(last + 1)",
        "if stage <> ClosePayload",
        "~next_remaining: @HttpBodyCount = ",
        "if not next_remaining?",
        "return BodyMalformed",
        "end if",
        "remaining = next_remaining",
        "if remaining == 0",
        "if stage == FixedPayload",
        "stage = Complete",
        "else",
        "stage = ChunkDataCr",
        "end if",
        "end if",
        "end if",
        "when ChunkDataCr | ChunkDataLf",
    ]),
    (BODY, "read_body", "when ChunkSizeValid", "end case", [
        "when ChunkSizeValid",
        "remaining = chunk.size",
        "if total + remaining > HttpBodyCount'last",
        "return BodyLimitExceeded",
        "end if",
        "if remaining == 0",
        "stage = TrailerLine",
        "else",
        "stage = ChunkPayload",
        "end if",
        "end case",
    ]),
    (RESPONSE, "choose_frame", "if content_length?", "return ValidFrame(framing = UntilClose)", [
        "if content_length?",
        "size: HttpBodyCount = 0",
        "for digit in content_length",
        "~next: @HttpBodyCount = ",
        "if not next?",
        "return ExcessiveBody",
        "end if",
        "size = next",
        "end for",
        "return ValidFrame(framing = FixedLength(size = size))",
        "end if",
        "return ValidFrame(framing = UntilClose)",
    ]),
    (BODY, "read_body", "when ChunkDataCr | ChunkDataLf", "return BodyPending(state = state, bytes = decoded)", [
        "when ChunkDataCr | ChunkDataLf",
        "delimiter: Byte = input[cursor]",
        "cursor = Cursor(cursor + 1)",
        "if stage == ChunkDataCr",
        "if delimiter <> CR",
        "return BodyMalformed",
        "end if",
        "stage = ChunkDataLf",
        "else",
        "if delimiter <> LF",
        "return BodyMalformed",
        "end if",
        "stage = ChunkSizeLine",
        "end if",
        "when ChunkSizeLine | TrailerLine",
        "if protocol_bytes == MetadataCount'last",
        "return BodyLimitExceeded",
        "end if",
        "protocol_bytes = MetadataCount(protocol_bytes + 1)",
        "octet: Byte = input[cursor]",
        "cursor = Cursor(cursor + 1)",
        "if not have_cr",
        "if octet == CR",
        "have_cr = TRUE",
        "else",
        "if octet == LF",
        "return BodyMalformed",
        "end if",
        "if stage == ChunkSizeLine",
        "if count(line) == MAX_CHUNK_LINE_BYTES",
        "return BodyLimitExceeded",
        "end if",
        "else",
        "if count(line) == MAX_HTTP_FIELD_LINE_BYTES",
        "return BodyLimitExceeded",
        "end if",
        "if count(line) == 0",
        "if trailers == TrailerCount'last",
        "return BodyLimitExceeded",
        "end if",
        "trailers = TrailerCount(trailers + 1)",
        "end if",
        "end if",
        "line = append(line, octet)",
        "end if",
        "else",
        "if octet <> LF",
        "return BodyMalformed",
        "end if",
        "if stage == ChunkSizeLine",
        "chunk: ChunkSize = decode_chunk_size(line)",
        "case chunk is",
        "when ChunkSizeInvalid",
        "return BodyMalformed",
        "when ChunkSizeExcessive",
        "return BodyLimitExceeded",
        "when ChunkSizeValid",
        "remaining = chunk.size",
        "if total + remaining > HttpBodyCount'last",
        "return BodyLimitExceeded",
        "end if",
        "if remaining == 0",
        "stage = TrailerLine",
        "else",
        "stage = ChunkPayload",
        "end if",
        "end case",
        "protocol_bytes = 0",
        "else",
        "if count(line) == 0",
        "stage = Complete",
        "else",
        "field: @HttpField = parse_field(line)",
        "if not field? or forbidden_trailer(field.name)",
        "return BodyMalformed",
        "end if",
        "end if",
        "end if",
        "line = List()",
        "have_cr = FALSE",
        "end if",
        "when Complete",
        "end case",
        "end while",
        "decoded: List(Byte) = output",
        "if stage == Complete or (stage == ClosePayload and eof)",
        "return BodyReady(bytes = decoded)",
        "end if",
        "if eof",
        "return BodyMalformed",
        "end if",
        "state: BodyReader = BodyReader(stage, remaining, total, line, have_cr, protocol_bytes, trailers)",
        "return BodyPending(state = state, bytes = decoded)",
    ]),
    (DNS, "decode_reply", "answer_count: @DnsWord = read_word(packet, ANSWER_COUNT_OFFSET)", "return ServerError", [
        "answer_count: @DnsWord = read_word(packet, ANSWER_COUNT_OFFSET)",
        "authority_count: @DnsWord = read_word(packet, AUTHORITY_COUNT_OFFSET)",
        "additional_count: @DnsWord = read_word(packet, ADDITIONAL_COUNT_OFFSET)",
        "if not answer_count? or not authority_count? or not additional_count? or",
        "answer_count > MAX_SECTION_RECORDS or authority_count > MAX_SECTION_RECORDS or",
        "additional_count > MAX_SECTION_RECORDS",
        "return IgnoreReply",
        "end if",
        "if Bits.bit_and(flags, TRUNCATED_FLAG) <> 0",
        "return RetryOverTcp",
        "end if",
        "answers: @WireSection = decode_section(packet, wire_name.after + QUESTION_TRAILER_BYTES, answer_count, TRUE)",
        "if not answers?",
        "return IgnoreReply",
        "end if",
        "answer_section: WireSection = answers",
        "authority: @WireSection = decode_section(packet, answer_section.after, authority_count, FALSE)",
        "if not authority?",
        "return IgnoreReply",
        "end if",
        "authority_section: WireSection = authority",
        "extra: @WireSection = decode_section(packet, authority_section.after, additional_count, FALSE)",
        "if not extra?",
        "return IgnoreReply",
        "end if",
        "extra_section: WireSection = extra",
        "if extra_section.after <> size + 1",
        "return IgnoreReply",
        "end if",
        "response_code: DnsWord = Bits.bit_and(flags, RESPONSE_CODE_MASK)",
        "if response_code == NO_ERROR",
        "return Answer(records = answer_section.records)",
        "end if",
        "if response_code == NAME_ERROR",
        "return NameError",
        "end if",
        "return ServerError",
    ]),
]

# The value of each Lean constant: (file, regex with one group, Lean name).
CONSTANTS = [
    (DNS, r"\n\s*type Offset is 1\.\.([0-9_]+)\n", "OFFSET_LAST"),
    (DNS, r"\n\s*type PointerHops is 0\.\.([0-9_]+)\n", "POINTER_HOPS_LAST"),
    (DNS, r"\n\s*type ExpandedLength is ([0-9_]+)\.\.[0-9_]+\n", "EXPANDED_FIRST"),
    (DNS, r"\n\s*type ExpandedLength is [0-9_]+\.\.([0-9_]+)\n", "EXPANDED_LAST"),
    (DNS, r"\n\s*MAX_LABEL_OCTETS = ([0-9_]+)\n", "MAX_LABEL_OCTETS"),
    (DNS, r"\n\s*DNS_WORD_OCTETS = ([0-9_]+)\n", "DNS_WORD_OCTETS"),
    (DNS, r"\n\s*POINTER_OCTET_START: FlagOctet = (0x[0-9A-Fa-f_]+)\n", "POINTER_OCTET_START"),
    (ADDRESS, r"\n\s*IP_OCTET_BASE: IpScope = ([0-9_]+)\n", "IP_OCTET_BASE"),
    (ADDRESS, r"\n\s*IP_ZERO_OCTET: Byte = ([0-9_]+)\n", "IP_ZERO_OCTET"),
    (LIMITS, r"\n\s*MAX_HTTP_CHUNK_SIZE_DIGITS = ([0-9_]+)\n", "CHUNK_DIGITS_LAST"),
    (LIMITS, r"\n\s*MAX_HTTP_CHUNK_EXTENSION_BYTES = ([0-9_]+)\n", "MAX_HTTP_CHUNK_EXTENSION_BYTES"),
    (BODY, r"\n\s*HEX_RADIX = ([0-9_]+)\n", "HEX_RADIX"),
    (BODY, r"\n\s*ZERO: Byte = (0x[0-9A-Fa-f_]+)\n", "ZERO"),
    (BODY, r"\n\s*NINE: Byte = (0x[0-9A-Fa-f_]+)\n", "NINE"),
    (BODY, r"\n\s*UPPER_A: Byte = (0x[0-9A-Fa-f_]+)\n", "UPPER_A"),
    (BODY, r"\n\s*UPPER_F: Byte = (0x[0-9A-Fa-f_]+)\n", "UPPER_F"),
    (BODY, r"\n\s*LOWER_A: Byte = (0x[0-9A-Fa-f_]+)\n", "LOWER_A"),
    (BODY, r"\n\s*LOWER_F: Byte = (0x[0-9A-Fa-f_]+)\n", "LOWER_F"),
    (BODY, r"\n\s*FIRST_HEX_LETTER: HexDigit = ([0-9_]+)\n", "FIRST_HEX_LETTER"),
    (RESPONSE, r"\n\s*ZERO: Byte = ([0-9_]+)\n", "ZERO"),
    (RESPONSE, r"\n\s*DECIMAL_RADIX: Byte = ([0-9_]+)\n", "DECIMAL_RADIX"),
    (BODY, r"\n\s*CR: Byte = (0x[0-9A-Fa-f_]+)\n", "CR"),
    (BODY, r"\n\s*LF: Byte = (0x[0-9A-Fa-f_]+)\n", "LF"),
    (LIMITS, r"\n\s*MAX_HTTP_TRAILER_FIELDS = ([0-9_]+)\n", "MAX_HTTP_TRAILER_FIELDS"),
    (DNS, r"\n\s*MAX_SECTION_RECORDS = ([0-9_]+)\n", "MAX_SECTION_RECORDS"),
    (DNS, r"\n\s*RR_TRAILER_BYTES = ([0-9_]+)\n", "RR_TRAILER_BYTES"),
    (DNS, r"\n\s*ID_OFFSET = ([0-9_]+)\n", "ID_OFFSET"),
    (DNS, r"\n\s*INTERNET_CLASS: DnsWord = ([0-9_]+)\n", "INTERNET_CLASS"),
    (DNS, r"\n\s*RECORD_A: DnsWord = ([0-9_]+)\n", "RECORD_A"),
    (DNS, r"\n\s*RECORD_AAAA: DnsWord = ([0-9_]+)\n", "RECORD_AAAA"),
    (DNS, r"\n\s*RECORD_CNAME: DnsWord = ([0-9_]+)\n", "RECORD_CNAME"),
    (DNS, r"\n\s*TRUNCATED_FLAG: DnsWord = (0x[0-9A-Fa-f_]+)\n", "TRUNCATED_FLAG"),
    (DNS, r"\n\s*RESPONSE_CODE_MASK: DnsWord = (0x[0-9A-Fa-f_]+)\n", "RESPONSE_CODE_MASK"),
    (DNS, r"\n\s*NO_ERROR: DnsWord = ([0-9_]+)\n", "NO_ERROR"),
    (DNS, r"\n\s*NAME_ERROR: DnsWord = ([0-9_]+)\n", "NAME_ERROR"),
    (ADDRESS, r"\n\s*IPV4_OCTETS = ([0-9_]+)\n", "IPV4_OCTETS"),
    (ADDRESS, r"\n\s*IPV6_OCTETS = ([0-9_]+)\n", "IPV6_OCTETS"),
]

# Constants defined as a product in the source: (file, regex with two groups, Lean name).
PRODUCTS = [
    (LIMITS, r"\n\s*MAX_HTTP_FIELD_LINE_BYTES = ([0-9_]+) \* ([0-9_]+)\n", "MAX_HTTP_FIELD_LINE_BYTES"),
    (LIMITS, r"\n\s*MAX_HTTP_HEAD_BYTES = ([0-9_]+) \* ([0-9_]+)\n", "MAX_HTTP_HEAD_BYTES"),
]

# Range types whose bounds are checked as text (they name constants checked above).
RANGES = [
    (BODY, r"\n\s*type Cursor is 1\.\.MAX_LENGTH \+ 1\n"),
    (BODY, r"\n\s*type ChunkDigits is 0\.\.MAX_HTTP_CHUNK_SIZE_DIGITS\n"),
    (BODY, r"\n\s*type HexDigit is 0\.\.15\n"),
    (RESPONSE, r"\n\s*type HttpBodyCount is 0\.\.MAX_HTTP_BODY_BYTES\n"),
    (LIST, r"\n\s*type ElementCount is 0\.\.MAX_LENGTH\n"),
    (BODY, r"\n\s*MAX_CHUNK_LINE_BYTES = MAX_HTTP_CHUNK_SIZE_DIGITS \+ MAX_HTTP_CHUNK_EXTENSION_BYTES\n"),
    (BODY, r"\n\s*type TrailerCount is 0\.\.MAX_HTTP_TRAILER_FIELDS\n"),
    (BODY, r"\n\s*type MetadataCount is 0\.\.MAX_HTTP_HEAD_BYTES\n"),
    (DNS, r"\n\s*type DnsWord is 0\.\.65_535\n"),
    (DNS, r"\n\s*QUESTION_TRAILER_BYTES = DNS_WORD_OCTETS \* 2\n"),
    (DNS, r"\n\s*RR_LENGTH_OFFSET = RR_TRAILER_BYTES - DNS_WORD_OCTETS\n"),
    (DNS, r"\n\s*FLAGS_OFFSET = ID_OFFSET \+ DNS_WORD_OCTETS\n"),
    (DNS, r"\n\s*QUESTION_COUNT_OFFSET = FLAGS_OFFSET \+ DNS_WORD_OCTETS\n"),
    (DNS, r"\n\s*ANSWER_COUNT_OFFSET = QUESTION_COUNT_OFFSET \+ DNS_WORD_OCTETS\n"),
    (DNS, r"\n\s*AUTHORITY_COUNT_OFFSET = ANSWER_COUNT_OFFSET \+ DNS_WORD_OCTETS\n"),
    (DNS, r"\n\s*ADDITIONAL_COUNT_OFFSET = AUTHORITY_COUNT_OFFSET \+ DNS_WORD_OCTETS\n"),
]

TOKEN = re.compile(r"\s*(0x[0-9A-Fa-f_]+|[0-9_]+|[A-Za-z_][A-Za-z0-9_]*(?:'[a-z]+)?(?:\.[A-Za-z_]+)?|[-+*(),])")
CASTS = {"Offset", "Cursor", "Cursor'try", "HttpBodyCount'try", "ElementCount", "ElementCount'try"}
NAMED = {"POINTER_OCTET_START", "IP_OCTET_BASE", "HEX_RADIX", "DECIMAL_RADIX", "ZERO", "NINE"}


class Translate:
    """Brava arithmetic to Lean. `ints` makes every name an `Int` (`(x : Int)`)."""

    def __init__(self, text, names, ints=False):
        self.toks, pos, text = [], 0, text.strip()
        while pos < len(text):
            m = TOKEN.match(text, pos)
            require(m, f"cannot read {text[pos:]!r}")
            self.toks.append(m.group(1))
            pos = m.end()
        self.i, self.names, self.ints = 0, names, ints

    def take(self, want=None):
        tok = self.toks[self.i] if self.i < len(self.toks) else None
        require(tok is not None and (want is None or tok == want), f"expected {want}, got {tok}")
        self.i += 1
        return tok

    def peek(self):
        return self.toks[self.i] if self.i < len(self.toks) else None

    def run(self):
        term = self.sum()
        require(self.peek() is None, "trailing tokens")
        return term

    def sum(self):
        term = self.product()
        while self.peek() in ("+", "-"):
            op = self.take()
            term = f"({term} {op} {self.product()})"
        return term

    def product(self):
        term = self.atom()
        while self.peek() == "*":
            self.take()
            term = f"({term} * {self.atom()})"
        return term

    def wrap(self, term):
        return f"({term} : Int)" if self.ints else term

    def atom(self):
        tok = self.take()
        if tok == "(":
            term = self.sum()
            self.take(")")
            return term
        if tok[0].isdigit():
            return str(int(tok.replace("_", ""), 0))
        if tok in CASTS:
            self.take("(")
            term = self.sum()
            self.take(")")
            return term
        if tok == "count":
            self.take("(")
            arg = self.take()
            self.take(")")
            require(arg in self.names, f"unmapped list {arg}")
            return self.wrap(self.names[arg] + "_count")
        if tok == "Discrete.code":
            self.take("(")
            arg = self.take()
            self.take(")")
            require(arg in self.names, f"unmapped code point {arg}")
            return self.wrap(self.names[arg])
        if tok in NAMED:
            return self.wrap(tok)
        require(tok in self.names, f"unmapped name {tok}")
        return self.wrap(self.names[tok])


def rhs(stmt):
    return stmt.split(" = ", 1)[1]


def matches(have, want):
    return len(have) == len(want) and all(
        h.startswith(w[1:]) if w.startswith("~") else h == w for h, w in zip(have, want))


def region(stmts, first, last):
    require(stmts.count(first) == 1, f"region start {first!r} not found once")
    a = stmts.index(first)
    require(last in stmts[a:], f"region end {last!r} not found")
    return stmts[a:stmts.index(last, a) + 1]


def generate(read):
    facts = []
    for path, pattern, lean in CONSTANTS:
        m = re.search(pattern, read(path))
        require(m, f"{path}: constant {pattern} not found")
        facts.append(f"theorem {lean}_src_{len(facts)} : {lean} = {int(m.group(1).replace('_', ''), 0)} := rfl")
    for path, pattern, lean in PRODUCTS:
        m = re.search(pattern, read(path))
        require(m, f"{path}: constant {pattern} not found")
        facts.append(f"theorem {lean}_src : {lean} = {int(m.group(1).replace('_', ''))} * {int(m.group(2).replace('_', ''))} := rfl")
    m = re.search(r"\n\s*MAX_HTTP_BODY_BYTES = ([0-9]+) \* ([0-9]+) \* ([0-9]+)\n", read(LIMITS))
    require(m, "MAX_HTTP_BODY_BYTES not found")
    facts.append(f"theorem BODY_LAST_src : BODY_LAST = {m.group(1)} * {m.group(2)} * {m.group(3)} := rfl")
    m = re.search(r"\n\s*HEADER_BYTES = ([0-9]+)\n\s*QUESTION_OFFSET = HEADER_BYTES \+ 1\n", read(DNS))
    require(m, "QUESTION_OFFSET not found")
    facts.append(f"theorem QUESTION_OFFSET_src : QUESTION_OFFSET = {m.group(1)} + 1 := rfl")
    m = re.search(r"`MAX_LENGTH = 2 \*\* ([0-9]+)`", read(SPEC))
    require(m, "MAX_LENGTH not found in docs/spec/17_library.md")
    facts.append(f"theorem MAX_LENGTH_src : MAX_LENGTH = 2 ^ {m.group(1)} := rfl")
    m = re.search(r'\n\s*DIGITS: String = "([^"]*)"\n', read(RESPONSE))
    require(m, "DIGITS not found")
    facts.append(f"theorem DIGITS_src : DIGITS = {[ord(c) for c in m.group(1)]} := rfl".replace("'", ""))
    for path, pattern in RANGES:
        require(re.search(pattern, read(path)), f"{path}: range {pattern} not found")

    for (path, name), want in PINNED.items():
        have = statements(body(read(path), name))
        require(matches(have, want), f"{name}: statements differ from the pinned list:\n"
                + "\n".join(f"  {h!r}" for h in have))
    regions = []
    for path, name, first, last, want in REGIONS:
        have = region(statements(body(read(path), name)), first, last)
        require(matches(have, want), f"{name} region {first!r}: statements differ from the pinned list:\n"
                + "\n".join(f"  {h!r}" for h in have))
        regions.append(have)

    dn = statements(body(read(DNS), "decode_name"))
    target = Translate(rhs(next(s for s in dn if s.startswith("target: "))), {"tag": "tag", "low": "low"}).run()
    cs = statements(body(read(BODY), "decode_chunk_size"))
    hexstep = Translate(rhs(next(s for s in cs if s.startswith("next: "))), {"size": "size", "digit": "digit"}).run()
    pay = regions[0]

    def step(prefix, ints):
        stmt = next(s for s in pay if s.startswith(prefix))
        names = {"input": "input", "cursor": "cursor", "size": "size", "total": "total", "remaining": "remaining"}
        return Translate(rhs(stmt), names, ints).run()

    available = step("available: ", False).replace("input_count", "count")
    total = step("next_total: ", False)
    through = step("through: ", True)
    left = step("next_remaining: ", True)
    decimal = Translate(rhs(next(s for s in regions[2] if s.startswith("next: "))),
                        {"size": "size", "digit": "code"}, True).run()
    facts += [
        f"theorem pointer_target_src (tag low : Nat) : pointerTarget tag low = {target} := rfl",
        f"theorem chunk_digit_src (size digit : Nat) : hexNext size digit = {hexstep} := rfl",
        f"theorem payload_available_src (count cursor : Nat) : availableOf count cursor = {available} := rfl",
        f"theorem payload_total_src (total size : Nat) : totalOf total size = {total} := rfl",
        f"theorem payload_through_src (cursor size : Nat) : throughOf cursor size = {through} := rfl",
        f"theorem payload_left_src (remaining size : Nat) : leftOf remaining size = {left} := rfl",
        f"theorem length_digit_src (size code : Nat) : decimalNext size code = {decimal} := rfl",
    ]
    names = re.findall(r'name == "([a-z-]+)"', " ".join(statements(body(read(BODY), "forbidden_trailer"))))
    require(len(names) == 6, "forbidden_trailer names not found")
    test = " || ".join(f'name == "{n}"' for n in names)
    facts.append(f"theorem forbidden_trailer_src (name : String) : forbiddenTrailer name = ({test}) := rfl")
    lines = "\n".join(facts)
    return f"""import NetCrypto.NetCodecImpl
/-! Generated by tools/check_net_codecs.py from net_dns.brava, net_address.brava,
net_http_body.brava, net_http_response.brava, net_http_limits.brava,
collections_list.brava and docs/spec/17_library.md: the constants and the
translated arithmetic of `decode_name`, `decode_chunk_size`, the payload
branch of `read_body` and the Content-Length loop of `choose_frame` are the
model of NetCrypto/NetCodecImpl.lean; every other statement of the
transcribed functions and regions is pinned. -/
namespace NetCrypto.NetCodecSource
open NetCrypto.NetCodec

{lines}

end NetCrypto.NetCodecSource
"""


def main():
    root, proof = Path(sys.argv[1]), Path(sys.argv[2])

    def read(rel):
        return (root / rel).read_text(encoding="utf-8").replace("\r\n", "\n")

    text = generate(read)
    if "--compare" in sys.argv[3:]:
        have = proof.read_text(encoding="utf-8").replace("\r\n", "\n")
        require(have == text, f"{proof} differs from the text the sources generate")
        print(f"{proof} matches the sources")
        return
    proof.write_text(text, encoding="utf-8", newline="\n")
    print(f"wrote {proof}")


if __name__ == "__main__":
    main()
